module

public import PeakReview.Proofs.Edge16S097.Part00006

/-! Terminal root 16. The kernel checks every transition on 162,673 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S097
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 3237 717) (Block.part data22_3 0 2167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3237 717 (by decide +kernel)) (Block.ok.part holds22_3 0 2167 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.part data22_2 307 2930)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 307 2930 (by decide +kernel))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 1300 2654) (Block.part data22_2 0 307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 1300 2654 (by decide +kernel)) (Block.ok.part holds22_2 0 307 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2397 1557) (Block.part data22_1 0 1300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2397 1557 (by decide +kernel)) (Block.ok.part holds22_1 0 1300 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2397)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2397 (by decide +kernel))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.part data21_10 1404 2441)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_10 1404 2441 (by decide +kernel))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_9 2456 1389) (Block.part data21_10 0 1404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2456 1389 (by decide +kernel)) (Block.ok.part holds21_10 0 1404 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_8 3472 372) (Block.part data21_9 0 2456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3472 372 (by decide +kernel)) (Block.ok.part holds21_9 0 2456 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.part data21_8 500 2972)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 500 2972 (by decide +kernel))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_7 1291 2554) (Block.part data21_8 0 500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1291 2554 (by decide +kernel)) (Block.ok.part holds21_8 0 500 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_6 1994 1850) (Block.part data21_7 0 1291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1994 1850 (by decide +kernel)) (Block.ok.part holds21_7 0 1291 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_5 2615 1230) (Block.part data21_6 0 1994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2615 1230 (by decide +kernel)) (Block.ok.part holds21_6 0 1994 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 3241 603) (Block.part data21_5 0 2615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3241 603 (by decide +kernel)) (Block.ok.part holds21_5 0 2615 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 3817 28) (Block.part data21_4 0 3241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3817 28 (by decide +kernel)) (Block.ok.part holds21_4 0 3241 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.part data21_3 570 3247)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 570 3247 (by decide +kernel))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 1215 2629) (Block.part data21_3 0 570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1215 2629 (by decide +kernel)) (Block.ok.part holds21_3 0 570 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2013 1832) (Block.part data21_2 0 1215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2013 1832 (by decide +kernel)) (Block.ok.part holds21_2 0 1215 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2892 952) (Block.part data21_1 0 2013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2892 952 (by decide +kernel)) (Block.ok.part holds21_1 0 2013 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2892)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2892 (by decide +kernel))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.part data20_13 97 3752)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_13 97 3752 (by decide +kernel))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_12 298 3551) (Block.part data20_13 0 97))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 298 3551 (by decide +kernel)) (Block.ok.part holds20_13 0 97 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_11 496 3353) (Block.part data20_12 0 298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 496 3353 (by decide +kernel)) (Block.ok.part holds20_12 0 298 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_10 610 3239) (Block.part data20_11 0 496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 610 3239 (by decide +kernel)) (Block.ok.part holds20_11 0 496 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_9 494 3355) (Block.part data20_10 0 610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 494 3355 (by decide +kernel)) (Block.ok.part holds20_10 0 610 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 303 3546) (Block.part data20_9 0 494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 303 3546 (by decide +kernel)) (Block.ok.part holds20_9 0 494 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 100 3748) (Block.part data20_8 0 303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 100 3748 (by decide +kernel)) (Block.ok.part holds20_8 0 303 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 3827 22) (Block.add data20_6 (Block.part data20_7 0 100)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 3827 22 (by decide +kernel)) (Block.ok.add holds20_6 (Block.ok.part holds20_7 0 100 (by decide +kernel))))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 3621 228) (Block.part data20_5 0 3827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3621 228 (by decide +kernel)) (Block.ok.part holds20_5 0 3827 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 3527 322) (Block.part data20_4 0 3621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 3527 322 (by decide +kernel)) (Block.ok.part holds20_4 0 3621 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 3556 293) (Block.part data20_3 0 3527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 3556 293 (by decide +kernel)) (Block.ok.part holds20_3 0 3527 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 3686 163) (Block.part data20_2 0 3556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3686 163 (by decide +kernel)) (Block.ok.part holds20_2 0 3556 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.part data20_1 29 3657)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_1 29 3657 (by decide +kernel))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 29))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 29 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_12 3761 171) data19_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 3761 171 (by decide +kernel)) holds19_13)

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_11 3452 480) (Block.part data19_12 0 3761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 3452 480 (by decide +kernel)) (Block.ok.part holds19_12 0 3761 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_10 3115 817) (Block.part data19_11 0 3452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3115 817 (by decide +kernel)) (Block.ok.part holds19_11 0 3452 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_9 2846 1087) (Block.part data19_10 0 3115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 2846 1087 (by decide +kernel)) (Block.ok.part holds19_10 0 3115 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 2394 1538) (Block.part data19_9 0 2846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2394 1538 (by decide +kernel)) (Block.ok.part holds19_9 0 2846 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 1905 2027) (Block.part data19_8 0 2394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 1905 2027 (by decide +kernel)) (Block.ok.part holds19_8 0 2394 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 1434 2498) (Block.part data19_7 0 1905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1434 2498 (by decide +kernel)) (Block.ok.part holds19_7 0 1905 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 930 3002) (Block.part data19_6 0 1434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 930 3002 (by decide +kernel)) (Block.ok.part holds19_6 0 1434 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 487 3446) (Block.part data19_5 0 930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 487 3446 (by decide +kernel)) (Block.ok.part holds19_5 0 930 (by decide +kernel)))
