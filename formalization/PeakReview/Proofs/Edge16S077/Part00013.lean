module

public import PeakReview.Proofs.Edge16S077.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,765 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S077
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_5 1409 2518) (Block.part data21_6 0 173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1409 2518 (by decide +kernel)) (Block.ok.part holds21_6 0 173 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_4 2782 1145) (Block.part data21_5 0 1409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2782 1145 (by decide +kernel)) (Block.ok.part holds21_5 0 1409 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.part data21_4 345 2437)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 345 2437 (by decide +kernel))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 1798 2129) (Block.part data21_4 0 345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1798 2129 (by decide +kernel)) (Block.ok.part holds21_4 0 345 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 3157 770) (Block.part data21_3 0 1798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3157 770 (by decide +kernel)) (Block.ok.part holds21_3 0 1798 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.part data21_2 523 2634)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 523 2634 (by decide +kernel))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 1850 2077) (Block.part data21_2 0 523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 1850 2077 (by decide +kernel)) (Block.ok.part holds21_2 0 523 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2992 935) (Block.part data21_1 0 1850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2992 935 (by decide +kernel)) (Block.ok.part holds21_1 0 1850 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2992)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2992 (by decide +kernel))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.part data20_18 864 2961)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_18 864 2961 (by decide +kernel))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_17 1558 2267) (Block.part data20_18 0 864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 1558 2267 (by decide +kernel)) (Block.ok.part holds20_18 0 864 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_16 2291 1534) (Block.part data20_17 0 1558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 2291 1534 (by decide +kernel)) (Block.ok.part holds20_17 0 1558 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_15 3027 797) (Block.part data20_16 0 2291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 3027 797 (by decide +kernel)) (Block.ok.part holds20_16 0 2291 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_14 3823 2) (Block.part data20_15 0 3027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 3823 2 (by decide +kernel)) (Block.ok.part holds20_15 0 3027 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.part data20_14 836 2987)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_14 836 2987 (by decide +kernel))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_13 1653 2172) (Block.part data20_14 0 836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 1653 2172 (by decide +kernel)) (Block.ok.part holds20_14 0 836 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_12 2502 1323) (Block.part data20_13 0 1653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2502 1323 (by decide +kernel)) (Block.ok.part holds20_13 0 1653 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_11 3238 586) (Block.part data20_12 0 2502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 3238 586 (by decide +kernel)) (Block.ok.part holds20_12 0 2502 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.part data20_11 28 3210)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_11 28 3210 (by decide +kernel))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_10 635 3190) (Block.part data20_11 0 28))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 635 3190 (by decide +kernel)) (Block.ok.part holds20_11 0 28 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_9 1063 2762) (Block.part data20_10 0 635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1063 2762 (by decide +kernel)) (Block.ok.part holds20_10 0 635 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_8 1312 2513) (Block.part data20_9 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1312 2513 (by decide +kernel)) (Block.ok.part holds20_9 0 1063 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 1393 2431) (Block.part data20_8 0 1312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1393 2431 (by decide +kernel)) (Block.ok.part holds20_8 0 1312 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 1433 2392) (Block.part data20_7 0 1393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1433 2392 (by decide +kernel)) (Block.ok.part holds20_7 0 1393 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 1556 2269) (Block.part data20_6 0 1433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1556 2269 (by decide +kernel)) (Block.ok.part holds20_6 0 1433 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 1715 2110) (Block.part data20_5 0 1556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1715 2110 (by decide +kernel)) (Block.ok.part holds20_5 0 1556 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 2008 1816) (Block.part data20_4 0 1715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2008 1816 (by decide +kernel)) (Block.ok.part holds20_4 0 1715 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 2327 1498) (Block.part data20_3 0 2008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2327 1498 (by decide +kernel)) (Block.ok.part holds20_3 0 2008 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 2858 967) (Block.part data20_2 0 2327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2858 967 (by decide +kernel)) (Block.ok.part holds20_2 0 2327 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3376 448) (Block.part data20_1 0 2858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3376 448 (by decide +kernel)) (Block.ok.part holds20_1 0 2858 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3376)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3376 (by decide +kernel))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.part data19_21 393 3624)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_21 393 3624 (by decide +kernel))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_20 648 3368) (Block.part data19_21 0 393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 648 3368 (by decide +kernel)) (Block.ok.part holds19_21 0 393 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_19 875 3142) (Block.part data19_20 0 648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 875 3142 (by decide +kernel)) (Block.ok.part holds19_20 0 648 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_18 904 3112) (Block.part data19_19 0 875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 904 3112 (by decide +kernel)) (Block.ok.part holds19_19 0 875 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_17 957 3060) (Block.part data19_18 0 904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 957 3060 (by decide +kernel)) (Block.ok.part holds19_18 0 904 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_16 1059 2957) (Block.part data19_17 0 957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 1059 2957 (by decide +kernel)) (Block.ok.part holds19_17 0 957 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_15 1026 2991) (Block.part data19_16 0 1059))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 1026 2991 (by decide +kernel)) (Block.ok.part holds19_16 0 1059 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_14 1161 2855) (Block.part data19_15 0 1026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 1161 2855 (by decide +kernel)) (Block.ok.part holds19_15 0 1026 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_13 1224 2793) (Block.part data19_14 0 1161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1224 2793 (by decide +kernel)) (Block.ok.part holds19_14 0 1161 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_12 1178 2838) (Block.part data19_13 0 1224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1178 2838 (by decide +kernel)) (Block.ok.part holds19_13 0 1224 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_11 1057 2959) (Block.part data19_12 0 1178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1057 2959 (by decide +kernel)) (Block.ok.part holds19_12 0 1178 (by decide +kernel)))
