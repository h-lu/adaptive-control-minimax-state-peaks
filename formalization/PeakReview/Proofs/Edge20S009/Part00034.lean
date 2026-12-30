module

public import PeakReview.Proofs.Edge20S009.Part00027

/-! Terminal root 20. The kernel checks every transition on 168,110 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 2260 1736) (Block.part data19_3 0 1826))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2260 1736 (by decide +kernel)) (Block.ok.part holds19_3 0 1826 (by decide +kernel)))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 2826 1170) (Block.part data19_2 0 2260))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 2826 1170 (by decide +kernel)) (Block.ok.part holds19_2 0 2260 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3364 632) (Block.part data19_1 0 2826))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3364 632 (by decide +kernel)) (Block.ok.part holds19_1 0 2826 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3364)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3364 (by decide +kernel))

theorem holds17_42 : Block.ok 20 data17_42 :=
  Block.pass (b := (Block.part data18_39 669 3310)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_39 669 3310 (by decide +kernel))

theorem holds17_41 : Block.ok 20 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_38 1259 2719) (Block.part data18_39 0 669))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 1259 2719 (by decide +kernel)) (Block.ok.part holds18_39 0 669 (by decide +kernel)))

theorem holds17_40 : Block.ok 20 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_37 1750 2228) (Block.part data18_38 0 1259))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 1750 2228 (by decide +kernel)) (Block.ok.part holds18_38 0 1259 (by decide +kernel)))

theorem holds17_39 : Block.ok 20 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_36 2161 1817) (Block.part data18_37 0 1750))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 2161 1817 (by decide +kernel)) (Block.ok.part holds18_37 0 1750 (by decide +kernel)))

theorem holds17_38 : Block.ok 20 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_35 2482 1496) (Block.part data18_36 0 2161))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 2482 1496 (by decide +kernel)) (Block.ok.part holds18_36 0 2161 (by decide +kernel)))

theorem holds17_37 : Block.ok 20 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_34 2940 1038) (Block.part data18_35 0 2482))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 2940 1038 (by decide +kernel)) (Block.ok.part holds18_35 0 2482 (by decide +kernel)))

theorem holds17_36 : Block.ok 20 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_33 3478 500) (Block.part data18_34 0 2940))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 3478 500 (by decide +kernel)) (Block.ok.part holds18_34 0 2940 (by decide +kernel)))

theorem holds17_35 : Block.ok 20 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_32 3835 143) (Block.part data18_33 0 3478))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 3835 143 (by decide +kernel)) (Block.ok.part holds18_33 0 3478 (by decide +kernel)))

theorem holds17_34 : Block.ok 20 data17_34 :=
  Block.pass (b := (Block.part data18_32 140 3695)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_32 140 3695 (by decide +kernel))

theorem holds17_33 : Block.ok 20 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_31 483 3495) (Block.part data18_32 0 140))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 483 3495 (by decide +kernel)) (Block.ok.part holds18_32 0 140 (by decide +kernel)))

theorem holds17_32 : Block.ok 20 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_30 998 2980) (Block.part data18_31 0 483))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 998 2980 (by decide +kernel)) (Block.ok.part holds18_31 0 483 (by decide +kernel)))

theorem holds17_31 : Block.ok 20 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_29 1457 2521) (Block.part data18_30 0 998))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 1457 2521 (by decide +kernel)) (Block.ok.part holds18_30 0 998 (by decide +kernel)))

theorem holds17_30 : Block.ok 20 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_28 1811 2167) (Block.part data18_29 0 1457))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 1811 2167 (by decide +kernel)) (Block.ok.part holds18_29 0 1457 (by decide +kernel)))

theorem holds17_29 : Block.ok 20 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_27 2137 1841) (Block.part data18_28 0 1811))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 2137 1841 (by decide +kernel)) (Block.ok.part holds18_28 0 1811 (by decide +kernel)))

theorem holds17_28 : Block.ok 20 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_26 2404 1574) (Block.part data18_27 0 2137))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 2404 1574 (by decide +kernel)) (Block.ok.part holds18_27 0 2137 (by decide +kernel)))

theorem holds17_27 : Block.ok 20 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_25 2665 1313) (Block.part data18_26 0 2404))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 2665 1313 (by decide +kernel)) (Block.ok.part holds18_26 0 2404 (by decide +kernel)))

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_24 2919 1059) (Block.part data18_25 0 2665))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 2919 1059 (by decide +kernel)) (Block.ok.part holds18_25 0 2665 (by decide +kernel)))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_23 3169 809) (Block.part data18_24 0 2919))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 3169 809 (by decide +kernel)) (Block.ok.part holds18_24 0 2919 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_22 3317 661) (Block.part data18_23 0 3169))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 3317 661 (by decide +kernel)) (Block.ok.part holds18_23 0 3169 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_21 3444 534) (Block.part data18_22 0 3317))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 3444 534 (by decide +kernel)) (Block.ok.part holds18_22 0 3317 (by decide +kernel)))

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_20 3811 167) (Block.part data18_21 0 3444))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 3811 167 (by decide +kernel)) (Block.ok.part holds18_21 0 3444 (by decide +kernel)))

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.part data18_20 190 3621)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_20 190 3621 (by decide +kernel))

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_19 733 3246) (Block.part data18_20 0 190))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 733 3246 (by decide +kernel)) (Block.ok.part holds18_20 0 190 (by decide +kernel)))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_18 1221 2757) (Block.part data18_19 0 733))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 1221 2757 (by decide +kernel)) (Block.ok.part holds18_19 0 733 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_17 1768 2210) (Block.part data18_18 0 1221))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 1768 2210 (by decide +kernel)) (Block.ok.part holds18_18 0 1221 (by decide +kernel)))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_16 2383 1595) (Block.part data18_17 0 1768))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 2383 1595 (by decide +kernel)) (Block.ok.part holds18_17 0 1768 (by decide +kernel)))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_15 2987 991) (Block.part data18_16 0 2383))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 2987 991 (by decide +kernel)) (Block.ok.part holds18_16 0 2383 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_14 3502 476) (Block.part data18_15 0 2987))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3502 476 (by decide +kernel)) (Block.ok.part holds18_15 0 2987 (by decide +kernel)))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_13 3883 95) (Block.part data18_14 0 3502))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3883 95 (by decide +kernel)) (Block.ok.part holds18_14 0 3502 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.part data18_13 67 3816)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_13 67 3816 (by decide +kernel))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_12 30 3948) (Block.part data18_13 0 67))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 30 3948 (by decide +kernel)) (Block.ok.part holds18_13 0 67 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_11 3 3975) (Block.part data18_12 0 30))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 3 3975 (by decide +kernel)) (Block.ok.part holds18_12 0 30 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_9 3939 39) (Block.add data18_10 (Block.part data18_11 0 3)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3939 39 (by decide +kernel)) (Block.ok.add holds18_10 (Block.ok.part holds18_11 0 3 (by decide +kernel))))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_8 3843 135) (Block.part data18_9 0 3939))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3843 135 (by decide +kernel)) (Block.ok.part holds18_9 0 3939 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_7 3690 288) (Block.part data18_8 0 3843))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 3690 288 (by decide +kernel)) (Block.ok.part holds18_8 0 3843 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 3602 376) (Block.part data18_7 0 3690))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 3602 376 (by decide +kernel)) (Block.ok.part holds18_7 0 3690 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 3486 492) (Block.part data18_6 0 3602))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 3486 492 (by decide +kernel)) (Block.ok.part holds18_6 0 3602 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 3389 589) (Block.part data18_5 0 3486))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3389 589 (by decide +kernel)) (Block.ok.part holds18_5 0 3486 (by decide +kernel)))
