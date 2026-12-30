module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S061.Data

/-! Terminal root 16. The kernel checks every transition on 162,956 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S061
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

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

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.part data23_0 1353 1254)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 1353 1254 (by decide +kernel))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1353)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1353 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2134 44) data22_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2134 44 (by decide +kernel)) holds22_1)

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2134)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2134 (by decide +kernel))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.part data21_1 1067 2124)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 1067 2124 (by decide +kernel))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2004 1186) (Block.part data21_1 0 1067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2004 1186 (by decide +kernel)) (Block.ok.part holds21_1 0 1067 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2004)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2004 (by decide +kernel))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.part data20_2 1943 2028)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_2 1943 2028 (by decide +kernel))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_1 3737 234) (Block.part data20_2 0 1943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3737 234 (by decide +kernel)) (Block.ok.part holds20_2 0 1943 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.part data20_1 1441 2296)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_1 1441 2296 (by decide +kernel))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_0 3434 537) (Block.part data20_1 0 1441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3434 537 (by decide +kernel)) (Block.ok.part holds20_1 0 1441 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.part data20_0 1531 1903)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 1531 1903 (by decide +kernel))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 1531)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 1531 (by decide +kernel))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.part data19_5 610 3152)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_5 610 3152 (by decide +kernel))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_4 1338 2424) (Block.part data19_5 0 610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1338 2424 (by decide +kernel)) (Block.ok.part holds19_5 0 610 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 2092 1670) (Block.part data19_4 0 1338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2092 1670 (by decide +kernel)) (Block.ok.part holds19_4 0 1338 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_2 2829 933) (Block.part data19_3 0 2092))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2829 933 (by decide +kernel)) (Block.ok.part holds19_3 0 2092 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_1 3694 68) (Block.part data19_2 0 2829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3694 68 (by decide +kernel)) (Block.ok.part holds19_2 0 2829 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.part data19_1 976 2718)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_1 976 2718 (by decide +kernel))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2206 1556) (Block.part data19_1 0 976))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2206 1556 (by decide +kernel)) (Block.ok.part holds19_1 0 976 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2206)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2206 (by decide +kernel))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.part data18_7 282 3585)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_7 282 3585 (by decide +kernel))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 726 3140) (Block.part data18_7 0 282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 726 3140 (by decide +kernel)) (Block.ok.part holds18_7 0 282 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 985 2882) (Block.part data18_6 0 726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 985 2882 (by decide +kernel)) (Block.ok.part holds18_6 0 726 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 1133 2733) (Block.part data18_5 0 985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 1133 2733 (by decide +kernel)) (Block.ok.part holds18_5 0 985 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 1309 2558) (Block.part data18_4 0 1133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1309 2558 (by decide +kernel)) (Block.ok.part holds18_4 0 1133 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 1706 2160) (Block.part data18_3 0 1309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1706 2160 (by decide +kernel)) (Block.ok.part holds18_3 0 1309 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 2263 1604) (Block.part data18_2 0 1706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2263 1604 (by decide +kernel)) (Block.ok.part holds18_2 0 1706 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 2958 908) (Block.part data18_1 0 2263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 2958 908 (by decide +kernel)) (Block.ok.part holds18_1 0 2263 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 2958)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 2958 (by decide +kernel))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_7 3975 9) data17_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3975 9 (by decide +kernel)) holds17_8)

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.part data17_7 114 3861)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_7 114 3861 (by decide +kernel))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 126 3859) (Block.part data17_7 0 114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 126 3859 (by decide +kernel)) (Block.ok.part holds17_7 0 114 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_4 3936 49) (Block.add data17_5 (Block.part data17_6 0 126)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3936 49 (by decide +kernel)) (Block.ok.add holds17_5 (Block.ok.part holds17_6 0 126 (by decide +kernel))))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 3898 86) (Block.part data17_4 0 3936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3898 86 (by decide +kernel)) (Block.ok.part holds17_4 0 3936 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 3819 166) (Block.part data17_3 0 3898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3819 166 (by decide +kernel)) (Block.ok.part holds17_3 0 3898 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 3846 138) (Block.part data17_2 0 3819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 3846 138 (by decide +kernel)) (Block.ok.part holds17_2 0 3819 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3857 127) (Block.part data17_1 0 3846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3857 127 (by decide +kernel)) (Block.ok.part holds17_1 0 3846 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3857)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3857 (by decide +kernel))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 2527 1243) data16_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 2527 1243 (by decide +kernel)) holds16_8)

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 1388 2382) (Block.part data16_7 0 2527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 1388 2382 (by decide +kernel)) (Block.ok.part holds16_7 0 2527 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 137 3633) (Block.part data16_6 0 1388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 137 3633 (by decide +kernel)) (Block.ok.part holds16_6 0 1388 (by decide +kernel)))
