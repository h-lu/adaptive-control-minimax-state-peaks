module

public import PeakReview.Proofs.Edge16S108.Part00048

/-! Terminal root 16. The kernel checks every transition on 167,955 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S108
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_49 2162 1844) (Block.part data20_50 0 1632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 2162 1844 (by decide +kernel)) (Block.ok.part holds20_50 0 1632 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_48 2669 1338) (Block.part data20_49 0 2162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 2669 1338 (by decide +kernel)) (Block.ok.part holds20_49 0 2162 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_47 3042 965) (Block.part data20_48 0 2669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 3042 965 (by decide +kernel)) (Block.ok.part holds20_48 0 2669 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_46 3379 627) (Block.part data20_47 0 3042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 3379 627 (by decide +kernel)) (Block.ok.part holds20_47 0 3042 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_45 3834 173) (Block.part data20_46 0 3379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 3834 173 (by decide +kernel)) (Block.ok.part holds20_46 0 3379 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.part data20_45 113 3721)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_45 113 3721 (by decide +kernel))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_44 371 3635) (Block.part data20_45 0 113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 371 3635 (by decide +kernel)) (Block.ok.part holds20_45 0 113 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_43 493 3514) (Block.part data20_44 0 371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 493 3514 (by decide +kernel)) (Block.ok.part holds20_44 0 371 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_42 645 3362) (Block.part data20_43 0 493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 645 3362 (by decide +kernel)) (Block.ok.part holds20_43 0 493 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_41 691 3315) (Block.part data20_42 0 645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 691 3315 (by decide +kernel)) (Block.ok.part holds20_42 0 645 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_40 698 3309) (Block.part data20_41 0 691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 698 3309 (by decide +kernel)) (Block.ok.part holds20_41 0 691 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_39 721 3286) (Block.part data20_40 0 698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 721 3286 (by decide +kernel)) (Block.ok.part holds20_40 0 698 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_38 926 3080) (Block.part data20_39 0 721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 926 3080 (by decide +kernel)) (Block.ok.part holds20_39 0 721 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_37 918 3089) (Block.part data20_38 0 926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 918 3089 (by decide +kernel)) (Block.ok.part holds20_38 0 926 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_36 822 3185) (Block.part data20_37 0 918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 822 3185 (by decide +kernel)) (Block.ok.part holds20_37 0 918 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_35 650 3356) (Block.part data20_36 0 822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 650 3356 (by decide +kernel)) (Block.ok.part holds20_36 0 822 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_34 525 3482) (Block.part data20_35 0 650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 525 3482 (by decide +kernel)) (Block.ok.part holds20_35 0 650 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_33 200 3806) (Block.part data20_34 0 525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 200 3806 (by decide +kernel)) (Block.ok.part holds20_34 0 525 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_31 3916 91) (Block.add data20_32 (Block.part data20_33 0 200)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 3916 91 (by decide +kernel)) (Block.ok.add holds20_32 (Block.ok.part holds20_33 0 200 (by decide +kernel))))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_30 3459 547) (Block.part data20_31 0 3916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 3459 547 (by decide +kernel)) (Block.ok.part holds20_31 0 3916 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_29 2996 1011) (Block.part data20_30 0 3459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 2996 1011 (by decide +kernel)) (Block.ok.part holds20_30 0 3459 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_28 2678 1329) (Block.part data20_29 0 2996))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 2678 1329 (by decide +kernel)) (Block.ok.part holds20_29 0 2996 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_27 2404 1602) (Block.part data20_28 0 2678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 2404 1602 (by decide +kernel)) (Block.ok.part holds20_28 0 2678 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_26 2074 1933) (Block.part data20_27 0 2404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 2074 1933 (by decide +kernel)) (Block.ok.part holds20_27 0 2404 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_25 1804 2203) (Block.part data20_26 0 2074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 1804 2203 (by decide +kernel)) (Block.ok.part holds20_26 0 2074 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_24 1596 2410) (Block.part data20_25 0 1804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 1596 2410 (by decide +kernel)) (Block.ok.part holds20_25 0 1804 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_23 1397 2610) (Block.part data20_24 0 1596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 1397 2610 (by decide +kernel)) (Block.ok.part holds20_24 0 1596 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_22 1188 2818) (Block.part data20_23 0 1397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 1188 2818 (by decide +kernel)) (Block.ok.part holds20_23 0 1397 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_21 964 3043) (Block.part data20_22 0 1188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 964 3043 (by decide +kernel)) (Block.ok.part holds20_22 0 1188 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_20 672 3335) (Block.part data20_21 0 964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 672 3335 (by decide +kernel)) (Block.ok.part holds20_21 0 964 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_19 360 3646) (Block.part data20_20 0 672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 360 3646 (by decide +kernel)) (Block.ok.part holds20_20 0 672 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_18 20 3987) (Block.part data20_19 0 360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 20 3987 (by decide +kernel)) (Block.ok.part holds20_19 0 360 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_16 3642 364) (Block.add data20_17 (Block.part data20_18 0 20)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 3642 364 (by decide +kernel)) (Block.ok.add holds20_17 (Block.ok.part holds20_18 0 20 (by decide +kernel))))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_15 3120 887) (Block.part data20_16 0 3642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 3120 887 (by decide +kernel)) (Block.ok.part holds20_16 0 3642 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_14 2817 1190) (Block.part data20_15 0 3120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2817 1190 (by decide +kernel)) (Block.ok.part holds20_15 0 3120 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_13 2345 1661) (Block.part data20_14 0 2817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2345 1661 (by decide +kernel)) (Block.ok.part holds20_14 0 2817 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_12 1910 2097) (Block.part data20_13 0 2345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 1910 2097 (by decide +kernel)) (Block.ok.part holds20_13 0 2345 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_11 1401 2605) (Block.part data20_12 0 1910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1401 2605 (by decide +kernel)) (Block.ok.part holds20_12 0 1910 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_10 882 3125) (Block.part data20_11 0 1401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 882 3125 (by decide +kernel)) (Block.ok.part holds20_11 0 1401 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_9 419 3588) (Block.part data20_10 0 882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 419 3588 (by decide +kernel)) (Block.ok.part holds20_10 0 882 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add data20_8 (Block.part data20_9 0 419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_8 (Block.ok.part holds20_9 0 419 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 3810 197) data20_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 3810 197 (by decide +kernel)) holds20_7)
