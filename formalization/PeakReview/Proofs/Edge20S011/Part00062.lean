module

public import PeakReview.Proofs.Edge20S011.Part00055

/-! Terminal root 20. The kernel checks every transition on 166,545 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_15 1962 1952) (Block.part data13_16 0 3141))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 1962 1952 (by decide +kernel)) (Block.ok.part holds13_16 0 3141 (by decide +kernel)))

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_14 733 3182) (Block.part data13_15 0 1962))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 733 3182 (by decide +kernel)) (Block.ok.part holds13_15 0 1962 (by decide +kernel)))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_12 3302 613) (Block.add data13_13 (Block.part data13_14 0 733)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 3302 613 (by decide +kernel)) (Block.ok.add holds13_13 (Block.ok.part holds13_14 0 733 (by decide +kernel))))

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_11 2093 1821) (Block.part data13_12 0 3302))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 2093 1821 (by decide +kernel)) (Block.ok.part holds13_12 0 3302 (by decide +kernel)))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_10 946 2969) (Block.part data13_11 0 2093))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 946 2969 (by decide +kernel)) (Block.ok.part holds13_11 0 2093 (by decide +kernel)))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 3872 43) (Block.add data13_9 (Block.part data13_10 0 946)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 3872 43 (by decide +kernel)) (Block.ok.add holds13_9 (Block.ok.part holds13_10 0 946 (by decide +kernel))))

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 2824 1090) (Block.part data13_8 0 3872))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 2824 1090 (by decide +kernel)) (Block.ok.part holds13_8 0 3872 (by decide +kernel)))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 1742 2173) (Block.part data13_7 0 2824))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 1742 2173 (by decide +kernel)) (Block.ok.part holds13_7 0 2824 (by decide +kernel)))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_5 718 3196) (Block.part data13_6 0 1742))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 718 3196 (by decide +kernel)) (Block.ok.part holds13_6 0 1742 (by decide +kernel)))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 3547 367) (Block.add data13_4 (Block.part data13_5 0 718)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 3547 367 (by decide +kernel)) (Block.ok.add holds13_4 (Block.ok.part holds13_5 0 718 (by decide +kernel))))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 2278 1637) (Block.part data13_3 0 3547))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 2278 1637 (by decide +kernel)) (Block.ok.part holds13_3 0 3547 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 1125 2789) (Block.part data13_2 0 2278))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 1125 2789 (by decide +kernel)) (Block.ok.part holds13_2 0 2278 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 1125))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 1125 (by decide +kernel)))

theorem holds11_15 : Block.ok 20 data11_15 :=
  Block.pass (b := (Block.add (Block.part data12_16 3732 242) data12_17)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_16 3732 242 (by decide +kernel)) holds12_17)

theorem holds11_14 : Block.ok 20 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_15 3339 634) (Block.part data12_16 0 3732))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_15 3339 634 (by decide +kernel)) (Block.ok.part holds12_16 0 3732 (by decide +kernel)))

theorem holds11_13 : Block.ok 20 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_14 2944 1030) (Block.part data12_15 0 3339))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 2944 1030 (by decide +kernel)) (Block.ok.part holds12_15 0 3339 (by decide +kernel)))

theorem holds11_12 : Block.ok 20 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_13 2672 1302) (Block.part data12_14 0 2944))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 2672 1302 (by decide +kernel)) (Block.ok.part holds12_14 0 2944 (by decide +kernel)))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_12 2337 1636) (Block.part data12_13 0 2672))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 2337 1636 (by decide +kernel)) (Block.ok.part holds12_13 0 2672 (by decide +kernel)))

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_11 1958 2016) (Block.part data12_12 0 2337))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 1958 2016 (by decide +kernel)) (Block.ok.part holds12_12 0 2337 (by decide +kernel)))

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_10 1509 2464) (Block.part data12_11 0 1958))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 1509 2464 (by decide +kernel)) (Block.ok.part holds12_11 0 1958 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_9 946 3028) (Block.part data12_10 0 1509))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 946 3028 (by decide +kernel)) (Block.ok.part holds12_10 0 1509 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_8 466 3508) (Block.part data12_9 0 946))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 466 3508 (by decide +kernel)) (Block.ok.part holds12_9 0 946 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 3850 124) (Block.add data12_7 (Block.part data12_8 0 466)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 3850 124 (by decide +kernel)) (Block.ok.add holds12_7 (Block.ok.part holds12_8 0 466 (by decide +kernel))))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 3241 732) (Block.part data12_6 0 3850))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 3241 732 (by decide +kernel)) (Block.ok.part holds12_6 0 3850 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 2760 1214) (Block.part data12_5 0 3241))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 2760 1214 (by decide +kernel)) (Block.ok.part holds12_5 0 3241 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 2248 1726) (Block.part data12_4 0 2760))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2248 1726 (by decide +kernel)) (Block.ok.part holds12_4 0 2760 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 1545 2428) (Block.part data12_3 0 2248))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1545 2428 (by decide +kernel)) (Block.ok.part holds12_3 0 2248 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 814 3160) (Block.part data12_2 0 1545))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 814 3160 (by decide +kernel)) (Block.ok.part holds12_2 0 1545 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 814))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 814 (by decide +kernel)))

theorem holds10_16 : Block.ok 20 data10_16 :=
  Block.pass (b := (Block.part data11_15 572 3417)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_15 572 3417 (by decide +kernel))

theorem holds10_15 : Block.ok 20 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_14 1005 2983) (Block.part data11_15 0 572))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_14 1005 2983 (by decide +kernel)) (Block.ok.part holds11_15 0 572 (by decide +kernel)))

theorem holds10_14 : Block.ok 20 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_13 1475 2514) (Block.part data11_14 0 1005))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_13 1475 2514 (by decide +kernel)) (Block.ok.part holds11_14 0 1005 (by decide +kernel)))

theorem holds10_13 : Block.ok 20 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_12 1842 2146) (Block.part data11_13 0 1475))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 1842 2146 (by decide +kernel)) (Block.ok.part holds11_13 0 1475 (by decide +kernel)))

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_11 2200 1789) (Block.part data11_12 0 1842))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 2200 1789 (by decide +kernel)) (Block.ok.part holds11_12 0 1842 (by decide +kernel)))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_10 2733 1255) (Block.part data11_11 0 2200))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 2733 1255 (by decide +kernel)) (Block.ok.part holds11_11 0 2200 (by decide +kernel)))

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_9 3012 977) (Block.part data11_10 0 2733))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 3012 977 (by decide +kernel)) (Block.ok.part holds11_10 0 2733 (by decide +kernel)))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_8 3152 836) (Block.part data11_9 0 3012))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 3152 836 (by decide +kernel)) (Block.ok.part holds11_9 0 3012 (by decide +kernel)))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_7 3259 730) (Block.part data11_8 0 3152))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 3259 730 (by decide +kernel)) (Block.ok.part holds11_8 0 3152 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_6 3368 620) (Block.part data11_7 0 3259))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3368 620 (by decide +kernel)) (Block.ok.part holds11_7 0 3259 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_5 3611 378) (Block.part data11_6 0 3368))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 3611 378 (by decide +kernel)) (Block.ok.part holds11_6 0 3368 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_4 3785 203) (Block.part data11_5 0 3611))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3785 203 (by decide +kernel)) (Block.ok.part holds11_5 0 3611 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_3 3751 238) (Block.part data11_4 0 3785))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3751 238 (by decide +kernel)) (Block.ok.part holds11_4 0 3785 (by decide +kernel)))
