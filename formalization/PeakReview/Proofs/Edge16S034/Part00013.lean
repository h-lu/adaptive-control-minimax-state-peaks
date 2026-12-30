module

public import PeakReview.Proofs.Edge16S034.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,218 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S034
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds26_24 : Block.ok 16 data26_24 :=
  Block.pass (b := (Block.part data27_16 426 3059)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_16 426 3059 (by decide +kernel))

theorem holds26_23 : Block.ok 16 data26_23 :=
  Block.pass (b := (Block.add (Block.part data27_15 1559 2460) (Block.part data27_16 0 426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_15 1559 2460 (by decide +kernel)) (Block.ok.part holds27_16 0 426 (by decide +kernel)))

theorem holds26_22 : Block.ok 16 data26_22 :=
  Block.pass (b := (Block.add (Block.part data27_14 2747 1272) (Block.part data27_15 0 1559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_14 2747 1272 (by decide +kernel)) (Block.ok.part holds27_15 0 1559 (by decide +kernel)))

theorem holds26_21 : Block.ok 16 data26_21 :=
  Block.pass (b := (Block.add (Block.part data27_13 3942 77) (Block.part data27_14 0 2747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_13 3942 77 (by decide +kernel)) (Block.ok.part holds27_14 0 2747 (by decide +kernel)))

theorem holds26_20 : Block.ok 16 data26_20 :=
  Block.pass (b := (Block.part data27_13 1103 2839)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_13 1103 2839 (by decide +kernel))

theorem holds26_19 : Block.ok 16 data26_19 :=
  Block.pass (b := (Block.add (Block.part data27_12 2266 1753) (Block.part data27_13 0 1103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_12 2266 1753 (by decide +kernel)) (Block.ok.part holds27_13 0 1103 (by decide +kernel)))

theorem holds26_18 : Block.ok 16 data26_18 :=
  Block.pass (b := (Block.add (Block.part data27_11 3430 588) (Block.part data27_12 0 2266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_11 3430 588 (by decide +kernel)) (Block.ok.part holds27_12 0 2266 (by decide +kernel)))

theorem holds26_17 : Block.ok 16 data26_17 :=
  Block.pass (b := (Block.part data27_11 457 2973)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_11 457 2973 (by decide +kernel))

theorem holds26_16 : Block.ok 16 data26_16 :=
  Block.pass (b := (Block.add (Block.part data27_10 1398 2621) (Block.part data27_11 0 457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_10 1398 2621 (by decide +kernel)) (Block.ok.part holds27_11 0 457 (by decide +kernel)))

theorem holds26_15 : Block.ok 16 data26_15 :=
  Block.pass (b := (Block.add (Block.part data27_9 2471 1548) (Block.part data27_10 0 1398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_9 2471 1548 (by decide +kernel)) (Block.ok.part holds27_10 0 1398 (by decide +kernel)))

theorem holds26_14 : Block.ok 16 data26_14 :=
  Block.pass (b := (Block.add (Block.part data27_8 3544 475) (Block.part data27_9 0 2471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 3544 475 (by decide +kernel)) (Block.ok.part holds27_9 0 2471 (by decide +kernel)))

theorem holds26_13 : Block.ok 16 data26_13 :=
  Block.pass (b := (Block.part data27_8 764 2780)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_8 764 2780 (by decide +kernel))

theorem holds26_12 : Block.ok 16 data26_12 :=
  Block.pass (b := (Block.add (Block.part data27_7 1861 2158) (Block.part data27_8 0 764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 1861 2158 (by decide +kernel)) (Block.ok.part holds27_8 0 764 (by decide +kernel)))

theorem holds26_11 : Block.ok 16 data26_11 :=
  Block.pass (b := (Block.add (Block.part data27_6 2765 1254) (Block.part data27_7 0 1861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_6 2765 1254 (by decide +kernel)) (Block.ok.part holds27_7 0 1861 (by decide +kernel)))

theorem holds26_10 : Block.ok 16 data26_10 :=
  Block.pass (b := (Block.part data27_6 118 2647)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_6 118 2647 (by decide +kernel))

theorem holds26_9 : Block.ok 16 data26_9 :=
  Block.pass (b := (Block.add (Block.part data27_5 1555 2464) (Block.part data27_6 0 118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 1555 2464 (by decide +kernel)) (Block.ok.part holds27_6 0 118 (by decide +kernel)))

theorem holds26_8 : Block.ok 16 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_4 3156 863) (Block.part data27_5 0 1555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 3156 863 (by decide +kernel)) (Block.ok.part holds27_5 0 1555 (by decide +kernel)))

theorem holds26_7 : Block.ok 16 data26_7 :=
  Block.pass (b := (Block.part data27_4 698 2458)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_4 698 2458 (by decide +kernel))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_3 2080 1939) (Block.part data27_4 0 698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 2080 1939 (by decide +kernel)) (Block.ok.part holds27_4 0 698 (by decide +kernel)))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_2 3428 591) (Block.part data27_3 0 2080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 3428 591 (by decide +kernel)) (Block.ok.part holds27_3 0 2080 (by decide +kernel)))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.part data27_2 903 2525)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_2 903 2525 (by decide +kernel))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_1 2303 1716) (Block.part data27_2 0 903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 2303 1716 (by decide +kernel)) (Block.ok.part holds27_2 0 903 (by decide +kernel)))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_0 3798 220) (Block.part data27_1 0 2303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 3798 220 (by decide +kernel)) (Block.ok.part holds27_1 0 2303 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.part data27_0 1605 2193)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 1605 2193 (by decide +kernel))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1605)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1605 (by decide +kernel))

theorem holds25_40 : Block.ok 16 data25_40 :=
  Block.pass (b := (Block.part data26_33 333 3629)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_33 333 3629 (by decide +kernel))

theorem holds25_39 : Block.ok 16 data25_39 :=
  Block.pass (b := (Block.add (Block.part data26_32 714 3248) (Block.part data26_33 0 333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_32 714 3248 (by decide +kernel)) (Block.ok.part holds26_33 0 333 (by decide +kernel)))

theorem holds25_38 : Block.ok 16 data25_38 :=
  Block.pass (b := (Block.add (Block.part data26_31 1273 2689) (Block.part data26_32 0 714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_31 1273 2689 (by decide +kernel)) (Block.ok.part holds26_32 0 714 (by decide +kernel)))

theorem holds25_37 : Block.ok 16 data25_37 :=
  Block.pass (b := (Block.add (Block.part data26_30 1784 2178) (Block.part data26_31 0 1273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_30 1784 2178 (by decide +kernel)) (Block.ok.part holds26_31 0 1273 (by decide +kernel)))

theorem holds25_36 : Block.ok 16 data25_36 :=
  Block.pass (b := (Block.add (Block.part data26_29 2200 1762) (Block.part data26_30 0 1784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_29 2200 1762 (by decide +kernel)) (Block.ok.part holds26_30 0 1784 (by decide +kernel)))

theorem holds25_35 : Block.ok 16 data25_35 :=
  Block.pass (b := (Block.add (Block.part data26_28 2688 1274) (Block.part data26_29 0 2200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_28 2688 1274 (by decide +kernel)) (Block.ok.part holds26_29 0 2200 (by decide +kernel)))

theorem holds25_34 : Block.ok 16 data25_34 :=
  Block.pass (b := (Block.add (Block.part data26_27 3281 680) (Block.part data26_28 0 2688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_27 3281 680 (by decide +kernel)) (Block.ok.part holds26_28 0 2688 (by decide +kernel)))

theorem holds25_33 : Block.ok 16 data25_33 :=
  Block.pass (b := (Block.add (Block.part data26_26 3722 240) (Block.part data26_27 0 3281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_26 3722 240 (by decide +kernel)) (Block.ok.part holds26_27 0 3281 (by decide +kernel)))

theorem holds25_32 : Block.ok 16 data25_32 :=
  Block.pass (b := (Block.part data26_26 39 3683)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_26 39 3683 (by decide +kernel))

theorem holds25_31 : Block.ok 16 data25_31 :=
  Block.pass (b := (Block.add (Block.part data26_25 290 3672) (Block.part data26_26 0 39))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_25 290 3672 (by decide +kernel)) (Block.ok.part holds26_26 0 39 (by decide +kernel)))

theorem holds25_30 : Block.ok 16 data25_30 :=
  Block.pass (b := (Block.add (Block.part data26_24 846 3116) (Block.part data26_25 0 290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_24 846 3116 (by decide +kernel)) (Block.ok.part holds26_25 0 290 (by decide +kernel)))

theorem holds25_29 : Block.ok 16 data25_29 :=
  Block.pass (b := (Block.add (Block.part data26_23 1577 2385) (Block.part data26_24 0 846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_23 1577 2385 (by decide +kernel)) (Block.ok.part holds26_24 0 846 (by decide +kernel)))

theorem holds25_28 : Block.ok 16 data25_28 :=
  Block.pass (b := (Block.add (Block.part data26_22 2132 1830) (Block.part data26_23 0 1577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_22 2132 1830 (by decide +kernel)) (Block.ok.part holds26_23 0 1577 (by decide +kernel)))

theorem holds25_27 : Block.ok 16 data25_27 :=
  Block.pass (b := (Block.add (Block.part data26_21 2769 1193) (Block.part data26_22 0 2132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_21 2769 1193 (by decide +kernel)) (Block.ok.part holds26_22 0 2132 (by decide +kernel)))

theorem holds25_26 : Block.ok 16 data25_26 :=
  Block.pass (b := (Block.add (Block.part data26_20 3312 649) (Block.part data26_21 0 2769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_20 3312 649 (by decide +kernel)) (Block.ok.part holds26_21 0 2769 (by decide +kernel)))

theorem holds25_25 : Block.ok 16 data25_25 :=
  Block.pass (b := (Block.add (Block.part data26_19 3777 185) (Block.part data26_20 0 3312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_19 3777 185 (by decide +kernel)) (Block.ok.part holds26_20 0 3312 (by decide +kernel)))

theorem holds25_24 : Block.ok 16 data25_24 :=
  Block.pass (b := (Block.part data26_19 248 3529)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_19 248 3529 (by decide +kernel))
