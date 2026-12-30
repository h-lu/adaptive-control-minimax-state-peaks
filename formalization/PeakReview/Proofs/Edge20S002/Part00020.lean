module

public import PeakReview.Proofs.Edge20S002.Part00013

/-! Terminal root 20. The kernel checks every transition on 168,526 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.part data19_10 1105 2849)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_10 1105 2849 (by decide +kernel))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_9 1992 1976) (Block.part data19_10 0 1105))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1992 1976 (by decide +kernel)) (Block.ok.part holds19_10 0 1105 (by decide +kernel)))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_8 2804 1164) (Block.part data19_9 0 1992))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2804 1164 (by decide +kernel)) (Block.ok.part holds19_9 0 1992 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_7 3693 275) (Block.part data19_8 0 2804))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3693 275 (by decide +kernel)) (Block.ok.part holds19_8 0 2804 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.part data19_7 727 2966)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_7 727 2966 (by decide +kernel))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_6 1712 2256) (Block.part data19_7 0 727))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1712 2256 (by decide +kernel)) (Block.ok.part holds19_7 0 727 (by decide +kernel)))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_5 2698 1270) (Block.part data19_6 0 1712))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 2698 1270 (by decide +kernel)) (Block.ok.part holds19_6 0 1712 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_4 3891 77) (Block.part data19_5 0 2698))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3891 77 (by decide +kernel)) (Block.ok.part holds19_5 0 2698 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.part data19_4 1056 2835)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_4 1056 2835 (by decide +kernel))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 2076 1892) (Block.part data19_4 0 1056))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2076 1892 (by decide +kernel)) (Block.ok.part holds19_4 0 1056 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_2 3027 941) (Block.part data19_3 0 2076))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3027 941 (by decide +kernel)) (Block.ok.part holds19_3 0 2076 (by decide +kernel)))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.part data19_2 198 2829)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_2 198 2829 (by decide +kernel))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 1255 2713) (Block.part data19_2 0 198))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1255 2713 (by decide +kernel)) (Block.ok.part holds19_2 0 198 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2385 1583) (Block.part data19_1 0 1255))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2385 1583 (by decide +kernel)) (Block.ok.part holds19_1 0 1255 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2385)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2385 (by decide +kernel))

theorem holds17_32 : Block.ok 20 data17_32 :=
  Block.pass (b := (Block.part data18_27 465 3564)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_27 465 3564 (by decide +kernel))

theorem holds17_31 : Block.ok 20 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_26 830 3198) (Block.part data18_27 0 465))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 830 3198 (by decide +kernel)) (Block.ok.part holds18_27 0 465 (by decide +kernel)))

theorem holds17_30 : Block.ok 20 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_25 1137 2891) (Block.part data18_26 0 830))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 1137 2891 (by decide +kernel)) (Block.ok.part holds18_26 0 830 (by decide +kernel)))

theorem holds17_29 : Block.ok 20 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_24 1534 2494) (Block.part data18_25 0 1137))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 1534 2494 (by decide +kernel)) (Block.ok.part holds18_25 0 1137 (by decide +kernel)))

theorem holds17_28 : Block.ok 20 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_23 1914 2114) (Block.part data18_24 0 1534))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 1914 2114 (by decide +kernel)) (Block.ok.part holds18_24 0 1534 (by decide +kernel)))

theorem holds17_27 : Block.ok 20 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_22 2331 1697) (Block.part data18_23 0 1914))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 2331 1697 (by decide +kernel)) (Block.ok.part holds18_23 0 1914 (by decide +kernel)))

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_21 2570 1458) (Block.part data18_22 0 2331))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 2570 1458 (by decide +kernel)) (Block.ok.part holds18_22 0 2331 (by decide +kernel)))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_20 2883 1145) (Block.part data18_21 0 2570))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 2883 1145 (by decide +kernel)) (Block.ok.part holds18_21 0 2570 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_19 3225 803) (Block.part data18_20 0 2883))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 3225 803 (by decide +kernel)) (Block.ok.part holds18_20 0 2883 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_18 3822 206) (Block.part data18_19 0 3225))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3822 206 (by decide +kernel)) (Block.ok.part holds18_19 0 3225 (by decide +kernel)))

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.part data18_18 323 3499)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_18 323 3499 (by decide +kernel))

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_17 943 3085) (Block.part data18_18 0 323))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 943 3085 (by decide +kernel)) (Block.ok.part holds18_18 0 323 (by decide +kernel)))

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_16 1632 2396) (Block.part data18_17 0 943))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 1632 2396 (by decide +kernel)) (Block.ok.part holds18_17 0 943 (by decide +kernel)))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_15 2343 1685) (Block.part data18_16 0 1632))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 2343 1685 (by decide +kernel)) (Block.ok.part holds18_16 0 1632 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_14 3148 880) (Block.part data18_15 0 2343))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3148 880 (by decide +kernel)) (Block.ok.part holds18_15 0 2343 (by decide +kernel)))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_13 3975 53) (Block.part data18_14 0 3148))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3975 53 (by decide +kernel)) (Block.ok.part holds18_14 0 3148 (by decide +kernel)))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.part data18_13 641 3334)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_13 641 3334 (by decide +kernel))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_12 1131 2897) (Block.part data18_13 0 641))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1131 2897 (by decide +kernel)) (Block.ok.part holds18_13 0 641 (by decide +kernel)))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_11 1534 2494) (Block.part data18_12 0 1131))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 1534 2494 (by decide +kernel)) (Block.ok.part holds18_12 0 1131 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_10 1992 2036) (Block.part data18_11 0 1534))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1992 2036 (by decide +kernel)) (Block.ok.part holds18_11 0 1534 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_9 2517 1511) (Block.part data18_10 0 1992))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 2517 1511 (by decide +kernel)) (Block.ok.part holds18_10 0 1992 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_8 3016 1012) (Block.part data18_9 0 2517))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3016 1012 (by decide +kernel)) (Block.ok.part holds18_9 0 2517 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_7 3581 447) (Block.part data18_8 0 3016))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 3581 447 (by decide +kernel)) (Block.ok.part holds18_8 0 3016 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.part data18_7 401 3180)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_7 401 3180 (by decide +kernel))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_6 1216 2812) (Block.part data18_7 0 401))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1216 2812 (by decide +kernel)) (Block.ok.part holds18_7 0 401 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_5 1813 2215) (Block.part data18_6 0 1216))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 1813 2215 (by decide +kernel)) (Block.ok.part holds18_6 0 1216 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_4 2437 1591) (Block.part data18_5 0 1813))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 2437 1591 (by decide +kernel)) (Block.ok.part holds18_5 0 1813 (by decide +kernel)))
