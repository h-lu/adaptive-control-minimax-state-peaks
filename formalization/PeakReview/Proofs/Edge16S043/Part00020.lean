module

public import PeakReview.Proofs.Edge16S043.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,875 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S043
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3878 129) (Block.part data23_1 0 3822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3878 129 (by decide +kernel)) (Block.ok.part holds23_1 0 3822 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3878)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3878 (by decide +kernel))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.part data22_20 16 3881)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_20 16 3881 (by decide +kernel))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_19 23 3874) (Block.part data22_20 0 16))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 23 3874 (by decide +kernel)) (Block.ok.part holds22_20 0 16 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_18 175 3721) (Block.part data22_19 0 23))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 175 3721 (by decide +kernel)) (Block.ok.part holds22_19 0 23 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_17 311 3586) (Block.part data22_18 0 175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 311 3586 (by decide +kernel)) (Block.ok.part holds22_18 0 175 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_16 419 3478) (Block.part data22_17 0 311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 419 3478 (by decide +kernel)) (Block.ok.part holds22_17 0 311 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_15 473 3423) (Block.part data22_16 0 419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 473 3423 (by decide +kernel)) (Block.ok.part holds22_16 0 419 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_14 637 3260) (Block.part data22_15 0 473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 637 3260 (by decide +kernel)) (Block.ok.part holds22_15 0 473 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_13 805 3092) (Block.part data22_14 0 637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 805 3092 (by decide +kernel)) (Block.ok.part holds22_14 0 637 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_12 1166 2730) (Block.part data22_13 0 805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 1166 2730 (by decide +kernel)) (Block.ok.part holds22_13 0 805 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_11 1592 2305) (Block.part data22_12 0 1166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 1592 2305 (by decide +kernel)) (Block.ok.part holds22_12 0 1166 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_10 1889 2008) (Block.part data22_11 0 1592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1889 2008 (by decide +kernel)) (Block.ok.part holds22_11 0 1592 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_9 2262 1634) (Block.part data22_10 0 1889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2262 1634 (by decide +kernel)) (Block.ok.part holds22_10 0 1889 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_8 2629 1268) (Block.part data22_9 0 2262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 2629 1268 (by decide +kernel)) (Block.ok.part holds22_9 0 2262 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_7 2996 901) (Block.part data22_8 0 2629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2996 901 (by decide +kernel)) (Block.ok.part holds22_8 0 2629 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 3222 674) (Block.part data22_7 0 2996))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 3222 674 (by decide +kernel)) (Block.ok.part holds22_7 0 2996 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 3434 463) (Block.part data22_6 0 3222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 3434 463 (by decide +kernel)) (Block.ok.part holds22_6 0 3222 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 3470 427) (Block.part data22_5 0 3434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3470 427 (by decide +kernel)) (Block.ok.part holds22_5 0 3434 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 3521 375) (Block.part data22_4 0 3470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3521 375 (by decide +kernel)) (Block.ok.part holds22_4 0 3470 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 3591 306) (Block.part data22_3 0 3521))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3591 306 (by decide +kernel)) (Block.ok.part holds22_3 0 3521 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 3695 202) (Block.part data22_2 0 3591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3695 202 (by decide +kernel)) (Block.ok.part holds22_2 0 3591 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3715 181) (Block.part data22_1 0 3695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3715 181 (by decide +kernel)) (Block.ok.part holds22_1 0 3695 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3715)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3715 (by decide +kernel))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_20 3754 244) data21_21)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 3754 244 (by decide +kernel)) holds21_21)

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_19 3526 473) (Block.part data21_20 0 3754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 3526 473 (by decide +kernel)) (Block.ok.part holds21_20 0 3754 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_18 3386 612) (Block.part data21_19 0 3526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 3386 612 (by decide +kernel)) (Block.ok.part holds21_19 0 3526 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_17 3259 740) (Block.part data21_18 0 3386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 3259 740 (by decide +kernel)) (Block.ok.part holds21_18 0 3386 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_16 3161 837) (Block.part data21_17 0 3259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 3161 837 (by decide +kernel)) (Block.ok.part holds21_17 0 3259 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_15 3139 860) (Block.part data21_16 0 3161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 3139 860 (by decide +kernel)) (Block.ok.part holds21_16 0 3161 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_14 3069 929) (Block.part data21_15 0 3139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 3069 929 (by decide +kernel)) (Block.ok.part holds21_15 0 3139 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_13 2948 1051) (Block.part data21_14 0 3069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2948 1051 (by decide +kernel)) (Block.ok.part holds21_14 0 3069 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_12 2818 1180) (Block.part data21_13 0 2948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 2818 1180 (by decide +kernel)) (Block.ok.part holds21_13 0 2948 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_11 2788 1211) (Block.part data21_12 0 2818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2788 1211 (by decide +kernel)) (Block.ok.part holds21_12 0 2818 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_10 2800 1198) (Block.part data21_11 0 2788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2800 1198 (by decide +kernel)) (Block.ok.part holds21_11 0 2788 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_9 2849 1150) (Block.part data21_10 0 2800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2849 1150 (by decide +kernel)) (Block.ok.part holds21_10 0 2800 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_8 3000 998) (Block.part data21_9 0 2849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3000 998 (by decide +kernel)) (Block.ok.part holds21_9 0 2849 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 3176 823) (Block.part data21_8 0 3000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 3176 823 (by decide +kernel)) (Block.ok.part holds21_8 0 3000 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 3298 700) (Block.part data21_7 0 3176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3298 700 (by decide +kernel)) (Block.ok.part holds21_7 0 3176 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 3334 665) (Block.part data21_6 0 3298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3334 665 (by decide +kernel)) (Block.ok.part holds21_6 0 3298 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 3356 642) (Block.part data21_5 0 3334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3356 642 (by decide +kernel)) (Block.ok.part holds21_5 0 3334 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 3456 543) (Block.part data21_4 0 3356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3456 543 (by decide +kernel)) (Block.ok.part holds21_4 0 3356 (by decide +kernel)))
