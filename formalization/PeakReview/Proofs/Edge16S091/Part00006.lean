module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S091.Data

/-! Terminal root 16. The kernel checks every transition on 160,321 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S091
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

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.part data24_0 1729 1780)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 1729 1780 (by decide +kernel))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 1729)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 1729 (by decide +kernel))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2468 138) data23_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2468 138 (by decide +kernel)) holds23_1)

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2468)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2468 (by decide +kernel))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 1353 2396)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 1353 2396 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2524 1225) (Block.part data22_1 0 1353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2524 1225 (by decide +kernel)) (Block.ok.part holds22_1 0 1353 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2524)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2524 (by decide +kernel))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.part data21_2 937 2430)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 937 2430 (by decide +kernel))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 1852 1514) (Block.part data21_2 0 937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 1852 1514 (by decide +kernel)) (Block.ok.part holds21_2 0 937 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2602 764) (Block.part data21_1 0 1852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2602 764 (by decide +kernel)) (Block.ok.part holds21_1 0 1852 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2602)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2602 (by decide +kernel))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.part data20_3 709 2566)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_3 709 2566 (by decide +kernel))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 1641 1634) (Block.part data20_3 0 709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1641 1634 (by decide +kernel)) (Block.ok.part holds20_3 0 709 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 2256 1019) (Block.part data20_2 0 1641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2256 1019 (by decide +kernel)) (Block.ok.part holds20_2 0 1641 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2695 580) (Block.part data20_1 0 2256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2695 580 (by decide +kernel)) (Block.ok.part holds20_1 0 2256 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2695)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2695 (by decide +kernel))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 3354 53) data19_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3354 53 (by decide +kernel)) holds19_4)

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 3398 8) (Block.part data19_3 0 3354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3398 8 (by decide +kernel)) (Block.ok.part holds19_3 0 3354 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 3166 241) (Block.part data19_2 0 3398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3166 241 (by decide +kernel)) (Block.ok.part holds19_2 0 3398 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3043 363) (Block.part data19_1 0 3166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3043 363 (by decide +kernel)) (Block.ok.part holds19_1 0 3166 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3043)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3043 (by decide +kernel))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 3590 242) data18_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3590 242 (by decide +kernel)) holds18_4)

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 3504 327) (Block.part data18_3 0 3590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 3504 327 (by decide +kernel)) (Block.ok.part holds18_3 0 3590 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 3278 554) (Block.part data18_2 0 3504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 3278 554 (by decide +kernel)) (Block.ok.part holds18_2 0 3504 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3362 469) (Block.part data18_1 0 3278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3362 469 (by decide +kernel)) (Block.ok.part holds18_1 0 3278 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3362)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3362 (by decide +kernel))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 3668 268) data17_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3668 268 (by decide +kernel)) holds17_4)

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 3475 460) (Block.part data17_3 0 3668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3475 460 (by decide +kernel)) (Block.ok.part holds17_3 0 3668 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 3328 608) (Block.part data17_2 0 3475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 3328 608 (by decide +kernel)) (Block.ok.part holds17_2 0 3475 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3513 422) (Block.part data17_1 0 3328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3513 422 (by decide +kernel)) (Block.ok.part holds17_1 0 3328 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3513)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3513 (by decide +kernel))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_3 3363 330) data16_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3363 330 (by decide +kernel)) holds16_4)

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_2 3287 406) (Block.part data16_3 0 3363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3287 406 (by decide +kernel)) (Block.ok.part holds16_3 0 3363 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_1 3234 459) (Block.part data16_2 0 3287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 3234 459 (by decide +kernel)) (Block.ok.part holds16_2 0 3287 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_0 3396 296) (Block.part data16_1 0 3234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_0 3396 296 (by decide +kernel)) (Block.ok.part holds16_1 0 3234 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 3396)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 3396 (by decide +kernel))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 2507 853) data15_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 2507 853 (by decide +kernel)) holds15_4)

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 1621 1740) (Block.part data15_3 0 2507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 1621 1740 (by decide +kernel)) (Block.ok.part holds15_3 0 2507 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 757 2603) (Block.part data15_2 0 1621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 757 2603 (by decide +kernel)) (Block.ok.part holds15_2 0 1621 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 757 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2333 1215) data14_3)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2333 1215 (by decide +kernel)) holds14_3)

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1228 2320) (Block.part data14_2 0 2333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1228 2320 (by decide +kernel)) (Block.ok.part holds14_2 0 2333 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1228 (by decide +kernel)))
