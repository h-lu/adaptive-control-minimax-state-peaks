module

public import PeakReview.Proofs.Edge20S005.Part00013

/-! Terminal root 20. The kernel checks every transition on 168,127 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_9 3023 866) (Block.part data20_10 0 1987))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3023 866 (by decide +kernel)) (Block.ok.part holds20_10 0 1987 (by decide +kernel)))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.part data20_9 147 2876)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_9 147 2876 (by decide +kernel))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_8 1115 2773) (Block.part data20_9 0 147))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1115 2773 (by decide +kernel)) (Block.ok.part holds20_9 0 147 (by decide +kernel)))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_7 2283 1606) (Block.part data20_8 0 1115))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2283 1606 (by decide +kernel)) (Block.ok.part holds20_8 0 1115 (by decide +kernel)))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_6 3308 581) (Block.part data20_7 0 2283))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 3308 581 (by decide +kernel)) (Block.ok.part holds20_7 0 2283 (by decide +kernel)))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.part data20_6 385 2923)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_6 385 2923 (by decide +kernel))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_5 1098 2790) (Block.part data20_6 0 385))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1098 2790 (by decide +kernel)) (Block.ok.part holds20_6 0 385 (by decide +kernel)))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_4 1949 1940) (Block.part data20_5 0 1098))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1949 1940 (by decide +kernel)) (Block.ok.part holds20_5 0 1098 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_3 2706 1183) (Block.part data20_4 0 1949))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2706 1183 (by decide +kernel)) (Block.ok.part holds20_4 0 1949 (by decide +kernel)))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 3534 354) (Block.part data20_3 0 2706))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 3534 354 (by decide +kernel)) (Block.ok.part holds20_3 0 2706 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.part data20_2 481 3053)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_2 481 3053 (by decide +kernel))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 1408 2481) (Block.part data20_2 0 481))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1408 2481 (by decide +kernel)) (Block.ok.part holds20_2 0 481 (by decide +kernel)))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2524 1364) (Block.part data20_1 0 1408))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2524 1364 (by decide +kernel)) (Block.ok.part holds20_1 0 1408 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2524)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2524 (by decide +kernel))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.part data19_20 167 3864)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_20 167 3864 (by decide +kernel))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_19 389 3642) (Block.part data19_20 0 167))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 389 3642 (by decide +kernel)) (Block.ok.part holds19_20 0 167 (by decide +kernel)))

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_18 542 3489) (Block.part data19_19 0 389))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 542 3489 (by decide +kernel)) (Block.ok.part holds19_19 0 389 (by decide +kernel)))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_17 877 3154) (Block.part data19_18 0 542))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 877 3154 (by decide +kernel)) (Block.ok.part holds19_18 0 542 (by decide +kernel)))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_16 1250 2781) (Block.part data19_17 0 877))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 1250 2781 (by decide +kernel)) (Block.ok.part holds19_17 0 877 (by decide +kernel)))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_15 1799 2231) (Block.part data19_16 0 1250))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 1799 2231 (by decide +kernel)) (Block.ok.part holds19_16 0 1250 (by decide +kernel)))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_14 2670 1361) (Block.part data19_15 0 1799))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2670 1361 (by decide +kernel)) (Block.ok.part holds19_15 0 1799 (by decide +kernel)))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_13 3459 572) (Block.part data19_14 0 2670))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 3459 572 (by decide +kernel)) (Block.ok.part holds19_14 0 2670 (by decide +kernel)))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.part data19_13 208 3251)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_13 208 3251 (by decide +kernel))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_12 1012 3019) (Block.part data19_13 0 208))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1012 3019 (by decide +kernel)) (Block.ok.part holds19_13 0 208 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_11 1953 2078) (Block.part data19_12 0 1012))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1953 2078 (by decide +kernel)) (Block.ok.part holds19_12 0 1012 (by decide +kernel)))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_10 3069 961) (Block.part data19_11 0 1953))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3069 961 (by decide +kernel)) (Block.ok.part holds19_11 0 1953 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.part data19_10 323 2746)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_10 323 2746 (by decide +kernel))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_9 1439 2592) (Block.part data19_10 0 323))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1439 2592 (by decide +kernel)) (Block.ok.part holds19_10 0 323 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_8 2375 1656) (Block.part data19_9 0 1439))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2375 1656 (by decide +kernel)) (Block.ok.part holds19_9 0 1439 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_7 3180 851) (Block.part data19_8 0 2375))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3180 851 (by decide +kernel)) (Block.ok.part holds19_8 0 2375 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_6 3857 174) (Block.part data19_7 0 3180))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3857 174 (by decide +kernel)) (Block.ok.part holds19_7 0 3180 (by decide +kernel)))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.part data19_6 459 3398)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_6 459 3398 (by decide +kernel))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_5 1092 2938) (Block.part data19_6 0 459))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1092 2938 (by decide +kernel)) (Block.ok.part holds19_6 0 459 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_4 1934 2097) (Block.part data19_5 0 1092))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1934 2097 (by decide +kernel)) (Block.ok.part holds19_5 0 1092 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 2789 1242) (Block.part data19_4 0 1934))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2789 1242 (by decide +kernel)) (Block.ok.part holds19_4 0 1934 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_2 3656 375) (Block.part data19_3 0 2789))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3656 375 (by decide +kernel)) (Block.ok.part holds19_3 0 2789 (by decide +kernel)))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.part data19_2 621 3035)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_2 621 3035 (by decide +kernel))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 1682 2349) (Block.part data19_2 0 621))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1682 2349 (by decide +kernel)) (Block.ok.part holds19_2 0 621 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2773 1257) (Block.part data19_1 0 1682))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2773 1257 (by decide +kernel)) (Block.ok.part holds19_1 0 1682 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2773)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2773 (by decide +kernel))

theorem holds17_28 : Block.ok 20 data17_28 :=
  Block.pass (b := (Block.part data18_25 148 3843)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_25 148 3843 (by decide +kernel))

theorem holds17_27 : Block.ok 20 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_24 197 3794) (Block.part data18_25 0 148))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 197 3794 (by decide +kernel)) (Block.ok.part holds18_25 0 148 (by decide +kernel)))
