module

public import PeakReview.Proofs.Edge16S101S006.Part00020

/-! Terminal root 16. The kernel checks every transition on 168,237 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_23 2453 1572) (Block.part data7_24 0 2737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 2453 1572 (by decide +kernel)) (Block.ok.part holds7_24 0 2737 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_22 2307 1717) (Block.part data7_23 0 2453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 2307 1717 (by decide +kernel)) (Block.ok.part holds7_23 0 2453 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_21 1889 2136) (Block.part data7_22 0 2307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 1889 2136 (by decide +kernel)) (Block.ok.part holds7_22 0 2307 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_20 1533 2492) (Block.part data7_21 0 1889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 1533 2492 (by decide +kernel)) (Block.ok.part holds7_21 0 1889 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_19 1147 2877) (Block.part data7_20 0 1533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 1147 2877 (by decide +kernel)) (Block.ok.part holds7_20 0 1533 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_18 1009 3016) (Block.part data7_19 0 1147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 1009 3016 (by decide +kernel)) (Block.ok.part holds7_19 0 1147 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_17 832 3193) (Block.part data7_18 0 1009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 832 3193 (by decide +kernel)) (Block.ok.part holds7_18 0 1009 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_16 673 3351) (Block.part data7_17 0 832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 673 3351 (by decide +kernel)) (Block.ok.part holds7_17 0 832 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_15 565 3460) (Block.part data7_16 0 673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 565 3460 (by decide +kernel)) (Block.ok.part holds7_16 0 673 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_14 496 3529) (Block.part data7_15 0 565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 496 3529 (by decide +kernel)) (Block.ok.part holds7_15 0 565 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_13 550 3475) (Block.part data7_14 0 496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 550 3475 (by decide +kernel)) (Block.ok.part holds7_14 0 496 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_12 438 3586) (Block.part data7_13 0 550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 438 3586 (by decide +kernel)) (Block.ok.part holds7_13 0 550 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_11 276 3749) (Block.part data7_12 0 438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 276 3749 (by decide +kernel)) (Block.ok.part holds7_12 0 438 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_10 72 3953) (Block.part data7_11 0 276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 72 3953 (by decide +kernel)) (Block.ok.part holds7_11 0 276 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_8 3986 39) (Block.add data7_9 (Block.part data7_10 0 72)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 3986 39 (by decide +kernel)) (Block.ok.add holds7_9 (Block.ok.part holds7_10 0 72 (by decide +kernel))))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.part data7_8 1 3985)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_8 1 3985 (by decide +kernel))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_7 159 3866) (Block.part data7_8 0 1))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 159 3866 (by decide +kernel)) (Block.ok.part holds7_8 0 1 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_6 319 3705) (Block.part data7_7 0 159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 319 3705 (by decide +kernel)) (Block.ok.part holds7_7 0 159 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_5 253 3772) (Block.part data7_6 0 319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 253 3772 (by decide +kernel)) (Block.ok.part holds7_6 0 319 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 280 3745) (Block.part data7_5 0 253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 280 3745 (by decide +kernel)) (Block.ok.part holds7_5 0 253 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 238 3786) (Block.part data7_4 0 280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 238 3786 (by decide +kernel)) (Block.ok.part holds7_4 0 280 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 80 3945) (Block.part data7_3 0 238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 80 3945 (by decide +kernel)) (Block.ok.part holds7_3 0 238 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 130 3895) (Block.part data7_2 0 80))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 130 3895 (by decide +kernel)) (Block.ok.part holds7_2 0 80 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 130 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_26 2841 1178) data6_27)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_26 2841 1178 (by decide +kernel)) holds6_27)

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_25 1866 2152) (Block.part data6_26 0 2841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 1866 2152 (by decide +kernel)) (Block.ok.part holds6_26 0 2841 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_24 871 3148) (Block.part data6_25 0 1866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 871 3148 (by decide +kernel)) (Block.ok.part holds6_25 0 1866 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_22 3893 125) (Block.add data6_23 (Block.part data6_24 0 871)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 3893 125 (by decide +kernel)) (Block.ok.add holds6_23 (Block.ok.part holds6_24 0 871 (by decide +kernel))))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_21 2984 1035) (Block.part data6_22 0 3893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 2984 1035 (by decide +kernel)) (Block.ok.part holds6_22 0 3893 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_20 1937 2082) (Block.part data6_21 0 2984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 1937 2082 (by decide +kernel)) (Block.ok.part holds6_21 0 2984 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_19 871 3147) (Block.part data6_20 0 1937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 871 3147 (by decide +kernel)) (Block.ok.part holds6_20 0 1937 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_17 3940 79) (Block.add data6_18 (Block.part data6_19 0 871)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 3940 79 (by decide +kernel)) (Block.ok.add holds6_18 (Block.ok.part holds6_19 0 871 (by decide +kernel))))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_16 3022 996) (Block.part data6_17 0 3940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 3022 996 (by decide +kernel)) (Block.ok.part holds6_17 0 3940 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_15 2152 1867) (Block.part data6_16 0 3022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 2152 1867 (by decide +kernel)) (Block.ok.part holds6_16 0 3022 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_14 1240 2778) (Block.part data6_15 0 2152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 1240 2778 (by decide +kernel)) (Block.ok.part holds6_15 0 2152 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_13 473 3546) (Block.part data6_14 0 1240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 473 3546 (by decide +kernel)) (Block.ok.part holds6_14 0 1240 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_11 3561 457) (Block.add data6_12 (Block.part data6_13 0 473)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 3561 457 (by decide +kernel)) (Block.ok.add holds6_12 (Block.ok.part holds6_13 0 473 (by decide +kernel))))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_10 2762 1257) (Block.part data6_11 0 3561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 2762 1257 (by decide +kernel)) (Block.ok.part holds6_11 0 3561 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_9 1910 2109) (Block.part data6_10 0 2762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 1910 2109 (by decide +kernel)) (Block.ok.part holds6_10 0 2762 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_8 1126 2892) (Block.part data6_9 0 1910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 1126 2892 (by decide +kernel)) (Block.ok.part holds6_9 0 1910 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_7 429 3590) (Block.part data6_8 0 1126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 429 3590 (by decide +kernel)) (Block.ok.part holds6_8 0 1126 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 3842 176) (Block.add data6_6 (Block.part data6_7 0 429)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 3842 176 (by decide +kernel)) (Block.ok.add holds6_6 (Block.ok.part holds6_7 0 429 (by decide +kernel))))
