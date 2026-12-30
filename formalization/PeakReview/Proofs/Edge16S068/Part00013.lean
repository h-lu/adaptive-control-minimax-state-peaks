module

public import PeakReview.Proofs.Edge16S068.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,400 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S068
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.part data21_3 1813 1969)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 1813 1969 (by decide +kernel))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_2 3494 373) (Block.part data21_3 0 1813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3494 373 (by decide +kernel)) (Block.ok.part holds21_3 0 1813 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.part data21_2 1246 2248)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 1246 2248 (by decide +kernel))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 2769 1098) (Block.part data21_2 0 1246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2769 1098 (by decide +kernel)) (Block.ok.part holds21_2 0 1246 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.part data21_1 576 2193)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 576 2193 (by decide +kernel))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2308 1558) (Block.part data21_1 0 576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2308 1558 (by decide +kernel)) (Block.ok.part holds21_1 0 576 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2308)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2308 (by decide +kernel))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.part data20_18 1711 2197)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_18 1711 2197 (by decide +kernel))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_17 3333 575) (Block.part data20_18 0 1711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 3333 575 (by decide +kernel)) (Block.ok.part holds20_18 0 1711 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.part data20_17 843 2490)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_17 843 2490 (by decide +kernel))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_16 2245 1662) (Block.part data20_17 0 843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 2245 1662 (by decide +kernel)) (Block.ok.part holds20_17 0 843 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_15 3607 301) (Block.part data20_16 0 2245))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 3607 301 (by decide +kernel)) (Block.ok.part holds20_16 0 2245 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.part data20_15 997 2610)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_15 997 2610 (by decide +kernel))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_14 2211 1696) (Block.part data20_15 0 997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2211 1696 (by decide +kernel)) (Block.ok.part holds20_15 0 997 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_13 3425 483) (Block.part data20_14 0 2211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 3425 483 (by decide +kernel)) (Block.ok.part holds20_14 0 2211 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.part data20_13 628 2797)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_13 628 2797 (by decide +kernel))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_12 1671 2237) (Block.part data20_13 0 628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 1671 2237 (by decide +kernel)) (Block.ok.part holds20_13 0 628 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_11 2652 1255) (Block.part data20_12 0 1671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 2652 1255 (by decide +kernel)) (Block.ok.part holds20_12 0 1671 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_10 3744 164) (Block.part data20_11 0 2652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3744 164 (by decide +kernel)) (Block.ok.part holds20_11 0 2652 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.part data20_10 850 2894)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_10 850 2894 (by decide +kernel))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_9 1848 2059) (Block.part data20_10 0 850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1848 2059 (by decide +kernel)) (Block.ok.part holds20_10 0 850 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_8 2727 1181) (Block.part data20_9 0 1848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2727 1181 (by decide +kernel)) (Block.ok.part holds20_9 0 1848 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_7 3602 305) (Block.part data20_8 0 2727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 3602 305 (by decide +kernel)) (Block.ok.part holds20_8 0 2727 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.part data20_7 487 3115)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_7 487 3115 (by decide +kernel))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_6 1108 2800) (Block.part data20_7 0 487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1108 2800 (by decide +kernel)) (Block.ok.part holds20_7 0 487 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_5 1854 2054) (Block.part data20_6 0 1108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1854 2054 (by decide +kernel)) (Block.ok.part holds20_6 0 1108 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_4 2539 1368) (Block.part data20_5 0 1854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 2539 1368 (by decide +kernel)) (Block.ok.part holds20_5 0 1854 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_3 3286 622) (Block.part data20_4 0 2539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 3286 622 (by decide +kernel)) (Block.ok.part holds20_4 0 2539 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.part data20_3 88 3198)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_3 88 3198 (by decide +kernel))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 862 3045) (Block.part data20_3 0 88))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 862 3045 (by decide +kernel)) (Block.ok.part holds20_3 0 88 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 1831 2077) (Block.part data20_2 0 862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1831 2077 (by decide +kernel)) (Block.ok.part holds20_2 0 862 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2824 1083) (Block.part data20_1 0 1831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2824 1083 (by decide +kernel)) (Block.ok.part holds20_1 0 1831 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2824)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2824 (by decide +kernel))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.part data19_25 161 3818)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_25 161 3818 (by decide +kernel))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_24 275 3703) (Block.part data19_25 0 161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 275 3703 (by decide +kernel)) (Block.ok.part holds19_25 0 161 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_23 344 3634) (Block.part data19_24 0 275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 344 3634 (by decide +kernel)) (Block.ok.part holds19_24 0 275 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_22 299 3680) (Block.part data19_23 0 344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 299 3680 (by decide +kernel)) (Block.ok.part holds19_23 0 344 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_21 251 3727) (Block.part data19_22 0 299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 251 3727 (by decide +kernel)) (Block.ok.part holds19_22 0 299 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_20 206 3772) (Block.part data19_21 0 251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 206 3772 (by decide +kernel)) (Block.ok.part holds19_21 0 251 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_19 195 3783) (Block.part data19_20 0 206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 195 3783 (by decide +kernel)) (Block.ok.part holds19_20 0 206 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_18 125 3854) (Block.part data19_19 0 195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 125 3854 (by decide +kernel)) (Block.ok.part holds19_19 0 195 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_17 4 3974) (Block.part data19_18 0 125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 4 3974 (by decide +kernel)) (Block.ok.part holds19_18 0 125 (by decide +kernel)))
