module

public import PeakReview.Proofs.Edge16S057.Part00020

/-! Terminal root 16. The kernel checks every transition on 165,705 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S057
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_23 2393 1596) (Block.part data18_24 0 2989))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 2393 1596 (by decide +kernel)) (Block.ok.part holds18_24 0 2989 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_22 1818 2171) (Block.part data18_23 0 2393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 1818 2171 (by decide +kernel)) (Block.ok.part holds18_23 0 2393 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_21 1405 2583) (Block.part data18_22 0 1818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1405 2583 (by decide +kernel)) (Block.ok.part holds18_22 0 1818 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_20 1042 2947) (Block.part data18_21 0 1405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 1042 2947 (by decide +kernel)) (Block.ok.part holds18_21 0 1405 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_19 562 3427) (Block.part data18_20 0 1042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 562 3427 (by decide +kernel)) (Block.ok.part holds18_20 0 1042 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_18 137 3852) (Block.part data18_19 0 562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 137 3852 (by decide +kernel)) (Block.ok.part holds18_19 0 562 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_16 3814 174) (Block.add data18_17 (Block.part data18_18 0 137)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 3814 174 (by decide +kernel)) (Block.ok.add holds18_17 (Block.ok.part holds18_18 0 137 (by decide +kernel))))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_15 3505 484) (Block.part data18_16 0 3814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 3505 484 (by decide +kernel)) (Block.ok.part holds18_16 0 3814 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_14 3309 680) (Block.part data18_15 0 3505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3309 680 (by decide +kernel)) (Block.ok.part holds18_15 0 3505 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_13 3086 903) (Block.part data18_14 0 3309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3086 903 (by decide +kernel)) (Block.ok.part holds18_14 0 3309 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_12 2899 1090) (Block.part data18_13 0 3086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2899 1090 (by decide +kernel)) (Block.ok.part holds18_13 0 3086 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_11 2656 1333) (Block.part data18_12 0 2899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2656 1333 (by decide +kernel)) (Block.ok.part holds18_12 0 2899 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_10 2414 1574) (Block.part data18_11 0 2656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 2414 1574 (by decide +kernel)) (Block.ok.part holds18_11 0 2656 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_9 2074 1915) (Block.part data18_10 0 2414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 2074 1915 (by decide +kernel)) (Block.ok.part holds18_10 0 2414 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_8 1767 2222) (Block.part data18_9 0 2074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 1767 2222 (by decide +kernel)) (Block.ok.part holds18_9 0 2074 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 1536 2453) (Block.part data18_8 0 1767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1536 2453 (by decide +kernel)) (Block.ok.part holds18_8 0 1767 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 1320 2669) (Block.part data18_7 0 1536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1320 2669 (by decide +kernel)) (Block.ok.part holds18_7 0 1536 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 1151 2837) (Block.part data18_6 0 1320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 1151 2837 (by decide +kernel)) (Block.ok.part holds18_6 0 1320 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 857 3132) (Block.part data18_5 0 1151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 857 3132 (by decide +kernel)) (Block.ok.part holds18_5 0 1151 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 639 3350) (Block.part data18_4 0 857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 639 3350 (by decide +kernel)) (Block.ok.part holds18_4 0 857 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 531 3458) (Block.part data18_3 0 639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 531 3458 (by decide +kernel)) (Block.ok.part holds18_3 0 639 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 327 3662) (Block.part data18_2 0 531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 327 3662 (by decide +kernel)) (Block.ok.part holds18_2 0 531 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 327 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_23 3148 804) data17_24)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 3148 804 (by decide +kernel)) holds17_24)

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_22 2396 1556) (Block.part data17_23 0 3148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 2396 1556 (by decide +kernel)) (Block.ok.part holds17_23 0 3148 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_21 1613 2340) (Block.part data17_22 0 2396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 1613 2340 (by decide +kernel)) (Block.ok.part holds17_22 0 2396 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_20 757 3195) (Block.part data17_21 0 1613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 757 3195 (by decide +kernel)) (Block.ok.part holds17_21 0 1613 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_18 3952 1) (Block.add data17_19 (Block.part data17_20 0 757)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 3952 1 (by decide +kernel)) (Block.ok.add holds17_19 (Block.ok.part holds17_20 0 757 (by decide +kernel))))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_17 3133 819) (Block.part data17_18 0 3952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 3133 819 (by decide +kernel)) (Block.ok.part holds17_18 0 3952 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_16 2339 1613) (Block.part data17_17 0 3133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 2339 1613 (by decide +kernel)) (Block.ok.part holds17_17 0 3133 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_15 1529 2424) (Block.part data17_16 0 2339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1529 2424 (by decide +kernel)) (Block.ok.part holds17_16 0 2339 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_14 674 3278) (Block.part data17_15 0 1529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 674 3278 (by decide +kernel)) (Block.ok.part holds17_15 0 1529 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_12 3885 68) (Block.add data17_13 (Block.part data17_14 0 674)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3885 68 (by decide +kernel)) (Block.ok.add holds17_13 (Block.ok.part holds17_14 0 674 (by decide +kernel))))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_11 3177 775) (Block.part data17_12 0 3885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 3177 775 (by decide +kernel)) (Block.ok.part holds17_12 0 3885 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_10 2532 1420) (Block.part data17_11 0 3177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 2532 1420 (by decide +kernel)) (Block.ok.part holds17_11 0 3177 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 1841 2112) (Block.part data17_10 0 2532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 1841 2112 (by decide +kernel)) (Block.ok.part holds17_10 0 2532 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 1157 2795) (Block.part data17_9 0 1841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 1157 2795 (by decide +kernel)) (Block.ok.part holds17_9 0 1841 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 529 3423) (Block.part data17_8 0 1157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 529 3423 (by decide +kernel)) (Block.ok.part holds17_8 0 1157 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 3787 165) (Block.add data17_6 (Block.part data17_7 0 529)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 3787 165 (by decide +kernel)) (Block.ok.add holds17_6 (Block.ok.part holds17_7 0 529 (by decide +kernel))))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 3047 905) (Block.part data17_5 0 3787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3047 905 (by decide +kernel)) (Block.ok.part holds17_5 0 3787 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 2339 1614) (Block.part data17_4 0 3047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 2339 1614 (by decide +kernel)) (Block.ok.part holds17_4 0 3047 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 1633 2319) (Block.part data17_3 0 2339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 1633 2319 (by decide +kernel)) (Block.ok.part holds17_3 0 2339 (by decide +kernel)))
