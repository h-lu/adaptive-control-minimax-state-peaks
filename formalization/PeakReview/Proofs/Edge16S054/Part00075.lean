module

public import PeakReview.Proofs.Edge16S054.Part00068

/-! Terminal root 16. The kernel checks every transition on 167,004 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S054
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_22 3012 960) (Block.add data17_23 (Block.part data17_24 0 625)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 3012 960 (by decide +kernel)) (Block.ok.add holds17_23 (Block.ok.part holds17_24 0 625 (by decide +kernel))))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_21 1430 2543) (Block.part data17_22 0 3012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 1430 2543 (by decide +kernel)) (Block.ok.part holds17_22 0 3012 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 3806 166) (Block.add data17_20 (Block.part data17_21 0 1430)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 3806 166 (by decide +kernel)) (Block.ok.add holds17_20 (Block.ok.part holds17_21 0 1430 (by decide +kernel))))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 2168 1805) (Block.part data17_19 0 3806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 2168 1805 (by decide +kernel)) (Block.ok.part holds17_19 0 3806 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_17 566 3406) (Block.part data17_18 0 2168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 566 3406 (by decide +kernel)) (Block.ok.part holds17_18 0 2168 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 3246 727) (Block.add data17_16 (Block.part data17_17 0 566)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 3246 727 (by decide +kernel)) (Block.ok.add holds17_16 (Block.ok.part holds17_17 0 566 (by decide +kernel))))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 1700 2272) (Block.part data17_15 0 3246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 1700 2272 (by decide +kernel)) (Block.ok.part holds17_15 0 3246 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_13 231 3741) (Block.part data17_14 0 1700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 231 3741 (by decide +kernel)) (Block.ok.part holds17_14 0 1700 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 2953 1019) (Block.add data17_12 (Block.part data17_13 0 231)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2953 1019 (by decide +kernel)) (Block.ok.add holds17_12 (Block.ok.part holds17_13 0 231 (by decide +kernel))))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 1572 2400) (Block.part data17_11 0 2953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1572 2400 (by decide +kernel)) (Block.ok.part holds17_11 0 2953 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_9 312 3661) (Block.part data17_10 0 1572))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 312 3661 (by decide +kernel)) (Block.ok.part holds17_10 0 1572 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 3036 936) (Block.add data17_8 (Block.part data17_9 0 312)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3036 936 (by decide +kernel)) (Block.ok.add holds17_8 (Block.ok.part holds17_9 0 312 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 2026 1947) (Block.part data17_7 0 3036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2026 1947 (by decide +kernel)) (Block.ok.part holds17_7 0 3036 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 987 2985) (Block.part data17_6 0 2026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 987 2985 (by decide +kernel)) (Block.ok.part holds17_6 0 2026 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3768 205) (Block.add data17_4 (Block.part data17_5 0 987)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3768 205 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 987 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2546 1426) (Block.part data17_3 0 3768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2546 1426 (by decide +kernel)) (Block.ok.part holds17_3 0 3768 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1333 2639) (Block.part data17_2 0 2546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1333 2639 (by decide +kernel)) (Block.ok.part holds17_2 0 2546 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1333 (by decide +kernel)))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_23 2651 1375) data16_24)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 2651 1375 (by decide +kernel)) holds16_24)

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_22 1502 2523) (Block.part data16_23 0 2651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 1502 2523 (by decide +kernel)) (Block.ok.part holds16_23 0 2651 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_21 187 3839) (Block.part data16_22 0 1502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 187 3839 (by decide +kernel)) (Block.ok.part holds16_22 0 1502 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_19 2875 1150) (Block.add data16_20 (Block.part data16_21 0 187)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 2875 1150 (by decide +kernel)) (Block.ok.add holds16_20 (Block.ok.part holds16_21 0 187 (by decide +kernel))))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_18 1485 2541) (Block.part data16_19 0 2875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 1485 2541 (by decide +kernel)) (Block.ok.part holds16_19 0 2875 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_17 125 3901) (Block.part data16_18 0 1485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 125 3901 (by decide +kernel)) (Block.ok.part holds16_18 0 1485 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_15 2774 1252) (Block.add data16_16 (Block.part data16_17 0 125)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 2774 1252 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 125 (by decide +kernel))))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_14 1461 2565) (Block.part data16_15 0 2774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 1461 2565 (by decide +kernel)) (Block.ok.part holds16_15 0 2774 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 98 3927) (Block.part data16_14 0 1461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 98 3927 (by decide +kernel)) (Block.ok.part holds16_14 0 1461 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 2869 1156) (Block.add data16_12 (Block.part data16_13 0 98)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 2869 1156 (by decide +kernel)) (Block.ok.add holds16_12 (Block.ok.part holds16_13 0 98 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 1537 2489) (Block.part data16_11 0 2869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1537 2489 (by decide +kernel)) (Block.ok.part holds16_11 0 2869 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 431 3595) (Block.part data16_10 0 1537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 431 3595 (by decide +kernel)) (Block.ok.part holds16_10 0 1537 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 3358 668) (Block.add data16_8 (Block.part data16_9 0 431)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3358 668 (by decide +kernel)) (Block.ok.add holds16_8 (Block.ok.part holds16_9 0 431 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 2202 1824) (Block.part data16_7 0 3358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2202 1824 (by decide +kernel)) (Block.ok.part holds16_7 0 3358 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 1032 2993) (Block.part data16_6 0 2202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1032 2993 (by decide +kernel)) (Block.ok.part holds16_6 0 2202 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 3911 115) (Block.add data16_4 (Block.part data16_5 0 1032)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3911 115 (by decide +kernel)) (Block.ok.add holds16_4 (Block.ok.part holds16_5 0 1032 (by decide +kernel))))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2661 1364) (Block.part data16_3 0 3911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2661 1364 (by decide +kernel)) (Block.ok.part holds16_3 0 3911 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1357 2669) (Block.part data16_2 0 2661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1357 2669 (by decide +kernel)) (Block.ok.part holds16_2 0 2661 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1357 (by decide +kernel)))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_17 2928 1031) data15_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 2928 1031 (by decide +kernel)) holds15_18)

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_16 1899 2060) (Block.part data15_17 0 2928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 1899 2060 (by decide +kernel)) (Block.ok.part holds15_17 0 2928 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_15 827 3132) (Block.part data15_16 0 1899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 827 3132 (by decide +kernel)) (Block.ok.part holds15_16 0 1899 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_13 3768 191) (Block.add data15_14 (Block.part data15_15 0 827)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 3768 191 (by decide +kernel)) (Block.ok.add holds15_14 (Block.ok.part holds15_15 0 827 (by decide +kernel))))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 2756 1203) (Block.part data15_13 0 3768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 2756 1203 (by decide +kernel)) (Block.ok.part holds15_13 0 3768 (by decide +kernel)))
