module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S008.Data

/-! Terminal root 16. The kernel checks every transition on 156,315 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := data28_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds28_0

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := data27_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds27_0

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := data26_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds26_0

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := data25_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds25_0

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := data24_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds24_0

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := data23_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds23_0

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := data22_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds22_0

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.part data21_0 1574 1032)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 1574 1032 (by decide +kernel))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.part data21_0 755 819)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 755 819 (by decide +kernel))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 755)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 755 (by decide +kernel))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.part data20_2 461 2386)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_2 461 2386 (by decide +kernel))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_1 1397 1450) (Block.part data20_2 0 461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1397 1450 (by decide +kernel)) (Block.ok.part holds20_2 0 461 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_0 2524 322) (Block.part data20_1 0 1397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2524 322 (by decide +kernel)) (Block.ok.part holds20_1 0 1397 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.part data20_0 1152 1372)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 1152 1372 (by decide +kernel))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 1152)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 1152 (by decide +kernel))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.part data19_4 921 2709)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_4 921 2709 (by decide +kernel))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 1738 1892) (Block.part data19_4 0 921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1738 1892 (by decide +kernel)) (Block.ok.part holds19_4 0 921 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_2 2496 1134) (Block.part data19_3 0 1738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2496 1134 (by decide +kernel)) (Block.ok.part holds19_3 0 1738 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_1 3443 187) (Block.part data19_2 0 2496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3443 187 (by decide +kernel)) (Block.ok.part holds19_2 0 2496 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.part data19_1 941 2502)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_1 941 2502 (by decide +kernel))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2115 1514) (Block.part data19_1 0 941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2115 1514 (by decide +kernel)) (Block.ok.part holds19_1 0 941 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2115)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2115 (by decide +kernel))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_5 3518 173) data18_6)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 3518 173 (by decide +kernel)) holds18_6)

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_4 3686 5) (Block.part data18_5 0 3518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3686 5 (by decide +kernel)) (Block.ok.part holds18_5 0 3518 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.part data18_4 334 3352)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_4 334 3352 (by decide +kernel))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 773 2919) (Block.part data18_4 0 334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 773 2919 (by decide +kernel)) (Block.ok.part holds18_4 0 334 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 1299 2392) (Block.part data18_3 0 773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1299 2392 (by decide +kernel)) (Block.ok.part holds18_3 0 773 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 1871 1820) (Block.part data18_2 0 1299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1871 1820 (by decide +kernel)) (Block.ok.part holds18_2 0 1299 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 2700 991) (Block.part data18_1 0 1871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 2700 991 (by decide +kernel)) (Block.ok.part holds18_1 0 1871 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 2700)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 2700 (by decide +kernel))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_6 3184 530) data17_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 3184 530 (by decide +kernel)) holds17_7)

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_5 3159 555) (Block.part data17_6 0 3184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 3159 555 (by decide +kernel)) (Block.ok.part holds17_6 0 3184 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_4 3134 580) (Block.part data17_5 0 3159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3134 580 (by decide +kernel)) (Block.ok.part holds17_5 0 3159 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 3113 601) (Block.part data17_4 0 3134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3113 601 (by decide +kernel)) (Block.ok.part holds17_4 0 3134 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 3260 454) (Block.part data17_3 0 3113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3260 454 (by decide +kernel)) (Block.ok.part holds17_3 0 3113 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 3369 345) (Block.part data17_2 0 3260))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 3369 345 (by decide +kernel)) (Block.ok.part holds17_2 0 3260 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3568 145) (Block.part data17_1 0 3369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3568 145 (by decide +kernel)) (Block.ok.part holds17_1 0 3369 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3568)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3568 (by decide +kernel))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_6 3615 232) data16_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 3615 232 (by decide +kernel)) holds16_7)

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_5 3462 384) (Block.part data16_6 0 3615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3462 384 (by decide +kernel)) (Block.ok.part holds16_6 0 3615 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_4 3379 468) (Block.part data16_5 0 3462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 3379 468 (by decide +kernel)) (Block.ok.part holds16_5 0 3462 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_3 3390 457) (Block.part data16_4 0 3379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3390 457 (by decide +kernel)) (Block.ok.part holds16_4 0 3379 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_2 3417 429) (Block.part data16_3 0 3390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3417 429 (by decide +kernel)) (Block.ok.part holds16_3 0 3390 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_1 3428 419) (Block.part data16_2 0 3417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 3428 419 (by decide +kernel)) (Block.ok.part holds16_2 0 3417 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_0 3784 62) (Block.part data16_1 0 3428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_0 3784 62 (by decide +kernel)) (Block.ok.part holds16_1 0 3428 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 3784)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 3784 (by decide +kernel))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_6 3058 523) data15_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 3058 523 (by decide +kernel)) holds15_7)

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_5 2469 1113) (Block.part data15_6 0 3058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2469 1113 (by decide +kernel)) (Block.ok.part holds15_6 0 3058 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 1857 1724) (Block.part data15_5 0 2469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 1857 1724 (by decide +kernel)) (Block.ok.part holds15_5 0 2469 (by decide +kernel)))
