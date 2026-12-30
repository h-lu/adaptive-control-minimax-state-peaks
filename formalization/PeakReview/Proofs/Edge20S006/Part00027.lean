module

public import PeakReview.Proofs.Edge20S006.Part00020

/-! Terminal root 20. The kernel checks every transition on 166,745 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_12 723 3211) (Block.part data20_13 0 403))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 723 3211 (by decide +kernel)) (Block.ok.part holds20_13 0 403 (by decide +kernel)))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_11 1026 2907) (Block.part data20_12 0 723))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1026 2907 (by decide +kernel)) (Block.ok.part holds20_12 0 723 (by decide +kernel)))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_10 1418 2516) (Block.part data20_11 0 1026))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 1418 2516 (by decide +kernel)) (Block.ok.part holds20_11 0 1026 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_9 1793 2141) (Block.part data20_10 0 1418))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1793 2141 (by decide +kernel)) (Block.ok.part holds20_10 0 1418 (by decide +kernel)))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_8 2094 1840) (Block.part data20_9 0 1793))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2094 1840 (by decide +kernel)) (Block.ok.part holds20_9 0 1793 (by decide +kernel)))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_7 2389 1545) (Block.part data20_8 0 2094))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2389 1545 (by decide +kernel)) (Block.ok.part holds20_8 0 2094 (by decide +kernel)))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_6 2622 1312) (Block.part data20_7 0 2389))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2622 1312 (by decide +kernel)) (Block.ok.part holds20_7 0 2389 (by decide +kernel)))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_5 2967 967) (Block.part data20_6 0 2622))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2967 967 (by decide +kernel)) (Block.ok.part holds20_6 0 2622 (by decide +kernel)))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_4 3415 519) (Block.part data20_5 0 2967))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3415 519 (by decide +kernel)) (Block.ok.part holds20_5 0 2967 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_3 3893 41) (Block.part data20_4 0 3415))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 3893 41 (by decide +kernel)) (Block.ok.part holds20_4 0 3415 (by decide +kernel)))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.part data20_3 561 3332)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_3 561 3332 (by decide +kernel))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 1199 2735) (Block.part data20_3 0 561))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1199 2735 (by decide +kernel)) (Block.ok.part holds20_3 0 561 (by decide +kernel)))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 1961 1973) (Block.part data20_2 0 1199))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1961 1973 (by decide +kernel)) (Block.ok.part holds20_2 0 1199 (by decide +kernel)))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2741 1192) (Block.part data20_1 0 1961))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2741 1192 (by decide +kernel)) (Block.ok.part holds20_1 0 1961 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2741)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2741 (by decide +kernel))

theorem holds18_27 : Block.ok 20 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_24 3435 459) data19_25)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 3435 459 (by decide +kernel)) holds19_25)

theorem holds18_26 : Block.ok 20 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_23 3252 642) (Block.part data19_24 0 3435))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3252 642 (by decide +kernel)) (Block.ok.part holds19_24 0 3435 (by decide +kernel)))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_22 3204 689) (Block.part data19_23 0 3252))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 3204 689 (by decide +kernel)) (Block.ok.part holds19_23 0 3252 (by decide +kernel)))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_21 3575 319) (Block.part data19_22 0 3204))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 3575 319 (by decide +kernel)) (Block.ok.part holds19_22 0 3204 (by decide +kernel)))

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.part data19_21 356 3219)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_21 356 3219 (by decide +kernel))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_20 1185 2709) (Block.part data19_21 0 356))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 1185 2709 (by decide +kernel)) (Block.ok.part holds19_21 0 356 (by decide +kernel)))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_19 2052 1842) (Block.part data19_20 0 1185))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2052 1842 (by decide +kernel)) (Block.ok.part holds19_20 0 1185 (by decide +kernel)))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_18 2961 932) (Block.part data19_19 0 2052))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2961 932 (by decide +kernel)) (Block.ok.part holds19_19 0 2052 (by decide +kernel)))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.part data19_18 197 2764)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_18 197 2764 (by decide +kernel))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_17 1174 2720) (Block.part data19_18 0 197))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 1174 2720 (by decide +kernel)) (Block.ok.part holds19_18 0 197 (by decide +kernel)))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_16 1767 2127) (Block.part data19_17 0 1174))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 1767 2127 (by decide +kernel)) (Block.ok.part holds19_17 0 1174 (by decide +kernel)))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_15 2025 1869) (Block.part data19_16 0 1767))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 2025 1869 (by decide +kernel)) (Block.ok.part holds19_16 0 1767 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_14 2139 1754) (Block.part data19_15 0 2025))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2139 1754 (by decide +kernel)) (Block.ok.part holds19_15 0 2025 (by decide +kernel)))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_13 2071 1823) (Block.part data19_14 0 2139))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 2071 1823 (by decide +kernel)) (Block.ok.part holds19_14 0 2139 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_12 1952 1942) (Block.part data19_13 0 2071))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1952 1942 (by decide +kernel)) (Block.ok.part holds19_13 0 2071 (by decide +kernel)))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_11 1908 1985) (Block.part data19_12 0 1952))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1908 1985 (by decide +kernel)) (Block.ok.part holds19_12 0 1952 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_10 1876 2018) (Block.part data19_11 0 1908))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 1876 2018 (by decide +kernel)) (Block.ok.part holds19_11 0 1908 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_9 1928 1966) (Block.part data19_10 0 1876))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1928 1966 (by decide +kernel)) (Block.ok.part holds19_10 0 1876 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_8 1847 2047) (Block.part data19_9 0 1928))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 1847 2047 (by decide +kernel)) (Block.ok.part holds19_9 0 1928 (by decide +kernel)))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_7 1879 2014) (Block.part data19_8 0 1847))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 1879 2014 (by decide +kernel)) (Block.ok.part holds19_8 0 1847 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_6 2017 1877) (Block.part data19_7 0 1879))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 2017 1877 (by decide +kernel)) (Block.ok.part holds19_7 0 1879 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_5 2113 1781) (Block.part data19_6 0 2017))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 2113 1781 (by decide +kernel)) (Block.ok.part holds19_6 0 2017 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 2255 1639) (Block.part data19_5 0 2113))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2255 1639 (by decide +kernel)) (Block.ok.part holds19_5 0 2113 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 2510 1383) (Block.part data19_4 0 2255))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2510 1383 (by decide +kernel)) (Block.ok.part holds19_4 0 2255 (by decide +kernel)))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 2713 1181) (Block.part data19_3 0 2510))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2713 1181 (by decide +kernel)) (Block.ok.part holds19_3 0 2510 (by decide +kernel)))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 2933 961) (Block.part data19_2 0 2713))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 2933 961 (by decide +kernel)) (Block.ok.part holds19_2 0 2713 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3239 654) (Block.part data19_1 0 2933))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3239 654 (by decide +kernel)) (Block.ok.part holds19_1 0 2933 (by decide +kernel)))
