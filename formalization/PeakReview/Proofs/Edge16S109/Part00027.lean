module

public import PeakReview.Proofs.Edge16S109.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,794 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S109
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_20 2002 2007) (Block.part data19_21 0 2409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 2002 2007 (by decide +kernel)) (Block.ok.part holds19_21 0 2409 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_19 1602 2408) (Block.part data19_20 0 2002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1602 2408 (by decide +kernel)) (Block.ok.part holds19_20 0 2002 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_18 1132 2878) (Block.part data19_19 0 1602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1132 2878 (by decide +kernel)) (Block.ok.part holds19_19 0 1602 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_17 633 3377) (Block.part data19_18 0 1132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 633 3377 (by decide +kernel)) (Block.ok.part holds19_18 0 1132 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_16 91 3918) (Block.part data19_17 0 633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 91 3918 (by decide +kernel)) (Block.ok.part holds19_17 0 633 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_14 3479 531) (Block.add data19_15 (Block.part data19_16 0 91)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 3479 531 (by decide +kernel)) (Block.ok.add holds19_15 (Block.ok.part holds19_16 0 91 (by decide +kernel))))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_13 2926 1083) (Block.part data19_14 0 3479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 2926 1083 (by decide +kernel)) (Block.ok.part holds19_14 0 3479 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_12 2322 1688) (Block.part data19_13 0 2926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 2322 1688 (by decide +kernel)) (Block.ok.part holds19_13 0 2926 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_11 1733 2277) (Block.part data19_12 0 2322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1733 2277 (by decide +kernel)) (Block.ok.part holds19_12 0 2322 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_10 1242 2767) (Block.part data19_11 0 1733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 1242 2767 (by decide +kernel)) (Block.ok.part holds19_11 0 1733 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_9 799 3211) (Block.part data19_10 0 1242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 799 3211 (by decide +kernel)) (Block.ok.part holds19_10 0 1242 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 380 3630) (Block.part data19_9 0 799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 380 3630 (by decide +kernel)) (Block.ok.part holds19_9 0 799 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 95 3915) (Block.part data19_8 0 380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 95 3915 (by decide +kernel)) (Block.ok.part holds19_8 0 380 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_5 3939 71) (Block.add data19_6 (Block.part data19_7 0 95)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3939 71 (by decide +kernel)) (Block.ok.add holds19_6 (Block.ok.part holds19_7 0 95 (by decide +kernel))))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 3712 298) (Block.part data19_5 0 3939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3712 298 (by decide +kernel)) (Block.ok.part holds19_5 0 3939 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 3528 481) (Block.part data19_4 0 3712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3528 481 (by decide +kernel)) (Block.ok.part holds19_4 0 3712 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 3465 545) (Block.part data19_3 0 3528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3465 545 (by decide +kernel)) (Block.ok.part holds19_3 0 3528 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 3420 590) (Block.part data19_2 0 3465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3420 590 (by decide +kernel)) (Block.ok.part holds19_2 0 3465 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3571 438) (Block.part data19_1 0 3420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3571 438 (by decide +kernel)) (Block.ok.part holds19_1 0 3420 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3571)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3571 (by decide +kernel))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_23 3157 859) data18_24)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 3157 859 (by decide +kernel)) holds18_24)

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_22 2182 1834) (Block.part data18_23 0 3157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 2182 1834 (by decide +kernel)) (Block.ok.part holds18_23 0 3157 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_21 1331 2685) (Block.part data18_22 0 2182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1331 2685 (by decide +kernel)) (Block.ok.part holds18_22 0 2182 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_20 465 3551) (Block.part data18_21 0 1331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 465 3551 (by decide +kernel)) (Block.ok.part holds18_21 0 1331 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 3502 514) (Block.add data18_19 (Block.part data18_20 0 465)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3502 514 (by decide +kernel)) (Block.ok.add holds18_19 (Block.ok.part holds18_20 0 465 (by decide +kernel))))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 2471 1545) (Block.part data18_18 0 3502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2471 1545 (by decide +kernel)) (Block.ok.part holds18_18 0 3502 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_16 1186 2830) (Block.part data18_17 0 2471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 1186 2830 (by decide +kernel)) (Block.ok.part holds18_17 0 2471 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_15 7 4009) (Block.part data18_16 0 1186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 7 4009 (by decide +kernel)) (Block.ok.part holds18_16 0 1186 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 2772 1244) (Block.add data18_14 (Block.part data18_15 0 7)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 2772 1244 (by decide +kernel)) (Block.ok.add holds18_14 (Block.ok.part holds18_15 0 7 (by decide +kernel))))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 1583 2432) (Block.part data18_13 0 2772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1583 2432 (by decide +kernel)) (Block.ok.part holds18_13 0 2772 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 362 3654) (Block.part data18_12 0 1583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 362 3654 (by decide +kernel)) (Block.ok.part holds18_12 0 1583 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 3241 775) (Block.add data18_10 (Block.part data18_11 0 362)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3241 775 (by decide +kernel)) (Block.ok.add holds18_10 (Block.ok.part holds18_11 0 362 (by decide +kernel))))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 2079 1937) (Block.part data18_9 0 3241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2079 1937 (by decide +kernel)) (Block.ok.part holds18_9 0 3241 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 1058 2958) (Block.part data18_8 0 2079))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1058 2958 (by decide +kernel)) (Block.ok.part holds18_8 0 2079 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 34 3982) (Block.part data18_7 0 1058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 34 3982 (by decide +kernel)) (Block.ok.part holds18_7 0 1058 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 3153 863) (Block.add data18_5 (Block.part data18_6 0 34)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3153 863 (by decide +kernel)) (Block.ok.add holds18_5 (Block.ok.part holds18_6 0 34 (by decide +kernel))))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 2300 1716) (Block.part data18_4 0 3153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2300 1716 (by decide +kernel)) (Block.ok.part holds18_4 0 3153 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 1470 2546) (Block.part data18_3 0 2300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1470 2546 (by decide +kernel)) (Block.ok.part holds18_3 0 2300 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 638 3378) (Block.part data18_2 0 1470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 638 3378 (by decide +kernel)) (Block.ok.part holds18_2 0 1470 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 638 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 2792 1193) data17_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 2792 1193 (by decide +kernel)) holds17_19)

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_17 1632 2354) (Block.part data17_18 0 2792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 1632 2354 (by decide +kernel)) (Block.ok.part holds17_18 0 2792 (by decide +kernel)))
