module

public import PeakReview.Proofs.Press8.Part00280

/-! Terminal root 8. The kernel checks every transition on 166,286 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_10 : Block.ok 8 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_11 2960 1014) data23_12)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 2960 1014 (by decide +kernel)) holds23_12)

theorem holds22_9 : Block.ok 8 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_10 1878 2096) (Block.part data23_11 0 2960))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 1878 2096 (by decide +kernel)) (Block.ok.part holds23_11 0 2960 (by decide +kernel)))

theorem holds22_8 : Block.ok 8 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_9 995 2979) (Block.part data23_10 0 1878))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 995 2979 (by decide +kernel)) (Block.ok.part holds23_10 0 1878 (by decide +kernel)))

theorem holds22_7 : Block.ok 8 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_8 428 3546) (Block.part data23_9 0 995))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 428 3546 (by decide +kernel)) (Block.ok.part holds23_9 0 995 (by decide +kernel)))

theorem holds22_6 : Block.ok 8 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_6 3714 259) (Block.add data23_7 (Block.part data23_8 0 428)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 3714 259 (by decide +kernel)) (Block.ok.add holds23_7 (Block.ok.part holds23_8 0 428 (by decide +kernel))))

theorem holds22_5 : Block.ok 8 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_5 3013 961) (Block.part data23_6 0 3714))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 3013 961 (by decide +kernel)) (Block.ok.part holds23_6 0 3714 (by decide +kernel)))

theorem holds22_4 : Block.ok 8 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_4 2147 1827) (Block.part data23_5 0 3013))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 2147 1827 (by decide +kernel)) (Block.ok.part holds23_5 0 3013 (by decide +kernel)))

theorem holds22_3 : Block.ok 8 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_3 1763 2211) (Block.part data23_4 0 2147))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 1763 2211 (by decide +kernel)) (Block.ok.part holds23_4 0 2147 (by decide +kernel)))

theorem holds22_2 : Block.ok 8 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_2 1165 2809) (Block.part data23_3 0 1763))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 1165 2809 (by decide +kernel)) (Block.ok.part holds23_3 0 1763 (by decide +kernel)))

theorem holds22_1 : Block.ok 8 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_1 504 3470) (Block.part data23_2 0 1165))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 504 3470 (by decide +kernel)) (Block.ok.part holds23_2 0 1165 (by decide +kernel)))

theorem holds22_0 : Block.ok 8 data22_0 :=
  Block.pass (b := (Block.add data23_0 (Block.part data23_1 0 504))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds23_0 (Block.ok.part holds23_1 0 504 (by decide +kernel)))

theorem holds21_8 : Block.ok 8 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_9 2864 1207) data22_10)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2864 1207 (by decide +kernel)) holds22_10)

theorem holds21_7 : Block.ok 8 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_8 1587 2484) (Block.part data22_9 0 2864))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1587 2484 (by decide +kernel)) (Block.ok.part holds22_9 0 2864 (by decide +kernel)))

theorem holds21_6 : Block.ok 8 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_7 526 3545) (Block.part data22_8 0 1587))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 526 3545 (by decide +kernel)) (Block.ok.part holds22_8 0 1587 (by decide +kernel)))

theorem holds21_5 : Block.ok 8 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_5 3584 487) (Block.add data22_6 (Block.part data22_7 0 526)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 3584 487 (by decide +kernel)) (Block.ok.add holds22_6 (Block.ok.part holds22_7 0 526 (by decide +kernel))))

theorem holds21_4 : Block.ok 8 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_4 2930 1141) (Block.part data22_5 0 3584))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2930 1141 (by decide +kernel)) (Block.ok.part holds22_5 0 3584 (by decide +kernel)))

theorem holds21_3 : Block.ok 8 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_3 2142 1929) (Block.part data22_4 0 2930))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2142 1929 (by decide +kernel)) (Block.ok.part holds22_4 0 2930 (by decide +kernel)))

theorem holds21_2 : Block.ok 8 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_2 1475 2596) (Block.part data22_3 0 2142))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1475 2596 (by decide +kernel)) (Block.ok.part holds22_3 0 2142 (by decide +kernel)))

theorem holds21_1 : Block.ok 8 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_1 697 3374) (Block.part data22_2 0 1475))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 697 3374 (by decide +kernel)) (Block.ok.part holds22_2 0 1475 (by decide +kernel)))

theorem holds21_0 : Block.ok 8 data21_0 :=
  Block.pass (b := (Block.add data22_0 (Block.part data22_1 0 697))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds22_0 (Block.ok.part holds22_1 0 697 (by decide +kernel)))

theorem holds20_6 : Block.ok 8 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_7 2622 1398) data21_8)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2622 1398 (by decide +kernel)) holds21_8)

theorem holds20_5 : Block.ok 8 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_6 1225 2796) (Block.part data21_7 0 2622))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1225 2796 (by decide +kernel)) (Block.ok.part holds21_7 0 2622 (by decide +kernel)))

theorem holds20_4 : Block.ok 8 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_4 3992 29) (Block.add data21_5 (Block.part data21_6 0 1225)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3992 29 (by decide +kernel)) (Block.ok.add holds21_5 (Block.ok.part holds21_6 0 1225 (by decide +kernel))))

theorem holds20_3 : Block.ok 8 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_3 2995 1025) (Block.part data21_4 0 3992))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2995 1025 (by decide +kernel)) (Block.ok.part holds21_4 0 3992 (by decide +kernel)))

theorem holds20_2 : Block.ok 8 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 1880 2141) (Block.part data21_3 0 2995))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1880 2141 (by decide +kernel)) (Block.ok.part holds21_3 0 2995 (by decide +kernel)))

theorem holds20_1 : Block.ok 8 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 981 3039) (Block.part data21_2 0 1880))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 981 3039 (by decide +kernel)) (Block.ok.part holds21_2 0 1880 (by decide +kernel)))

theorem holds20_0 : Block.ok 8 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 981))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 981 (by decide +kernel)))

theorem holds19_4 : Block.ok 8 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_5 2148 1756) data20_6)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2148 1756 (by decide +kernel)) holds20_6)

theorem holds19_3 : Block.ok 8 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_4 554 3351) (Block.part data20_5 0 2148))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 554 3351 (by decide +kernel)) (Block.ok.part holds20_5 0 2148 (by decide +kernel)))

theorem holds19_2 : Block.ok 8 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 2860 1045) (Block.add data20_3 (Block.part data20_4 0 554)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2860 1045 (by decide +kernel)) (Block.ok.add holds20_3 (Block.ok.part holds20_4 0 554 (by decide +kernel))))

theorem holds19_1 : Block.ok 8 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 1440 2464) (Block.part data20_2 0 2860))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1440 2464 (by decide +kernel)) (Block.ok.part holds20_2 0 2860 (by decide +kernel)))

theorem holds19_0 : Block.ok 8 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 1440))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 1440 (by decide +kernel)))

theorem holds18_2 : Block.ok 8 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_3 1133 2644) data19_4)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1133 2644 (by decide +kernel)) holds19_4)

theorem holds18_1 : Block.ok 8 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 2548 1229) (Block.add data19_2 (Block.part data19_3 0 1133)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 2548 1229 (by decide +kernel)) (Block.ok.add holds19_2 (Block.ok.part holds19_3 0 1133 (by decide +kernel))))

theorem holds18_0 : Block.ok 8 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 2548))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 2548 (by decide +kernel)))

theorem holds17_1 : Block.ok 8 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 2101 1951) data18_2)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2101 1951 (by decide +kernel)) holds18_2)

theorem holds17_0 : Block.ok 8 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 2101))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 2101 (by decide +kernel)))

theorem holds16_1 : Block.ok 8 data16_1 :=
  Block.pass (b := (Block.part data17_1 28 3999)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_1 28 3999 (by decide +kernel))

theorem holds16_0 : Block.ok 8 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 28))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 28 (by decide +kernel)))

theorem holds15_1 : Block.ok 8 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_0 2855 103) data16_1)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_0 2855 103 (by decide +kernel)) holds16_1)

theorem holds15_0 : Block.ok 8 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 2855)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 2855 (by decide +kernel))

theorem holds14_1 : Block.ok 8 data14_1 :=
  Block.pass (b := (Block.part data15_1 326 3015)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_1 326 3015 (by decide +kernel))

theorem holds14_0 : Block.ok 8 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 326))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 326 (by decide +kernel)))
