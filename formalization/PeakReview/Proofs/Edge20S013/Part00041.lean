module

public import PeakReview.Proofs.Edge20S013.Part00034

/-! Terminal root 20. The kernel checks every transition on 168,057 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_31 : Block.ok 20 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_30 136 3825) (Block.part data18_31 0 208))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 136 3825 (by decide +kernel)) (Block.ok.part holds18_31 0 208 (by decide +kernel)))

theorem holds17_30 : Block.ok 20 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_29 15 3946) (Block.part data18_30 0 136))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 15 3946 (by decide +kernel)) (Block.ok.part holds18_30 0 136 (by decide +kernel)))

theorem holds17_29 : Block.ok 20 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_27 3785 176) (Block.add data18_28 (Block.part data18_29 0 15)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 3785 176 (by decide +kernel)) (Block.ok.add holds18_28 (Block.ok.part holds18_29 0 15 (by decide +kernel))))

theorem holds17_28 : Block.ok 20 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_26 3572 389) (Block.part data18_27 0 3785))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 3572 389 (by decide +kernel)) (Block.ok.part holds18_27 0 3785 (by decide +kernel)))

theorem holds17_27 : Block.ok 20 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_25 3396 565) (Block.part data18_26 0 3572))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 3396 565 (by decide +kernel)) (Block.ok.part holds18_26 0 3572 (by decide +kernel)))

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_24 3143 818) (Block.part data18_25 0 3396))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 3143 818 (by decide +kernel)) (Block.ok.part holds18_25 0 3396 (by decide +kernel)))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_23 3061 900) (Block.part data18_24 0 3143))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 3061 900 (by decide +kernel)) (Block.ok.part holds18_24 0 3143 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_22 2866 1095) (Block.part data18_23 0 3061))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 2866 1095 (by decide +kernel)) (Block.ok.part holds18_23 0 3061 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_21 2737 1224) (Block.part data18_22 0 2866))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 2737 1224 (by decide +kernel)) (Block.ok.part holds18_22 0 2866 (by decide +kernel)))

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_20 2665 1296) (Block.part data18_21 0 2737))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 2665 1296 (by decide +kernel)) (Block.ok.part holds18_21 0 2737 (by decide +kernel)))

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_19 2601 1360) (Block.part data18_20 0 2665))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 2601 1360 (by decide +kernel)) (Block.ok.part holds18_20 0 2665 (by decide +kernel)))

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_18 2382 1578) (Block.part data18_19 0 2601))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 2382 1578 (by decide +kernel)) (Block.ok.part holds18_19 0 2601 (by decide +kernel)))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_17 2307 1654) (Block.part data18_18 0 2382))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2307 1654 (by decide +kernel)) (Block.ok.part holds18_18 0 2382 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_16 2300 1661) (Block.part data18_17 0 2307))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 2300 1661 (by decide +kernel)) (Block.ok.part holds18_17 0 2307 (by decide +kernel)))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_15 2187 1774) (Block.part data18_16 0 2300))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 2187 1774 (by decide +kernel)) (Block.ok.part holds18_16 0 2300 (by decide +kernel)))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_14 1826 2135) (Block.part data18_15 0 2187))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 1826 2135 (by decide +kernel)) (Block.ok.part holds18_15 0 2187 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_13 1677 2284) (Block.part data18_14 0 1826))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 1677 2284 (by decide +kernel)) (Block.ok.part holds18_14 0 1826 (by decide +kernel)))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_12 1517 2444) (Block.part data18_13 0 1677))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1517 2444 (by decide +kernel)) (Block.ok.part holds18_13 0 1677 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_11 1491 2470) (Block.part data18_12 0 1517))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 1491 2470 (by decide +kernel)) (Block.ok.part holds18_12 0 1517 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_10 1745 2216) (Block.part data18_11 0 1491))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1745 2216 (by decide +kernel)) (Block.ok.part holds18_11 0 1491 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_9 1932 2029) (Block.part data18_10 0 1745))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 1932 2029 (by decide +kernel)) (Block.ok.part holds18_10 0 1745 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_8 2248 1713) (Block.part data18_9 0 1932))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2248 1713 (by decide +kernel)) (Block.ok.part holds18_9 0 1932 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_7 2408 1553) (Block.part data18_8 0 2248))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2408 1553 (by decide +kernel)) (Block.ok.part holds18_8 0 2248 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_6 2762 1199) (Block.part data18_7 0 2408))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 2762 1199 (by decide +kernel)) (Block.ok.part holds18_7 0 2408 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_5 3329 632) (Block.part data18_6 0 2762))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 3329 632 (by decide +kernel)) (Block.ok.part holds18_6 0 2762 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_4 3760 201) (Block.part data18_5 0 3329))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3760 201 (by decide +kernel)) (Block.ok.part holds18_5 0 3329 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.part data18_4 183 3577)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_4 183 3577 (by decide +kernel))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 705 3256) (Block.part data18_4 0 183))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 705 3256 (by decide +kernel)) (Block.ok.part holds18_4 0 183 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 1372 2589) (Block.part data18_3 0 705))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1372 2589 (by decide +kernel)) (Block.ok.part holds18_3 0 705 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 2055 1906) (Block.part data18_2 0 1372))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2055 1906 (by decide +kernel)) (Block.ok.part holds18_2 0 1372 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 2763 1197) (Block.part data18_1 0 2055))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 2763 1197 (by decide +kernel)) (Block.ok.part holds18_1 0 2055 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 2763)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 2763 (by decide +kernel))

theorem holds16_52 : Block.ok 20 data16_52 :=
  Block.pass (b := (Block.add (Block.part data17_56 3435 564) data17_57)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_56 3435 564 (by decide +kernel)) holds17_57)

theorem holds16_51 : Block.ok 20 data16_51 :=
  Block.pass (b := (Block.add (Block.part data17_55 3051 948) (Block.part data17_56 0 3435))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_55 3051 948 (by decide +kernel)) (Block.ok.part holds17_56 0 3435 (by decide +kernel)))

theorem holds16_50 : Block.ok 20 data16_50 :=
  Block.pass (b := (Block.add (Block.part data17_54 2626 1373) (Block.part data17_55 0 3051))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_54 2626 1373 (by decide +kernel)) (Block.ok.part holds17_55 0 3051 (by decide +kernel)))

theorem holds16_49 : Block.ok 20 data16_49 :=
  Block.pass (b := (Block.add (Block.part data17_53 2416 1583) (Block.part data17_54 0 2626))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_53 2416 1583 (by decide +kernel)) (Block.ok.part holds17_54 0 2626 (by decide +kernel)))

theorem holds16_48 : Block.ok 20 data16_48 :=
  Block.pass (b := (Block.add (Block.part data17_52 2111 1888) (Block.part data17_53 0 2416))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_52 2111 1888 (by decide +kernel)) (Block.ok.part holds17_53 0 2416 (by decide +kernel)))

theorem holds16_47 : Block.ok 20 data16_47 :=
  Block.pass (b := (Block.add (Block.part data17_51 1882 2117) (Block.part data17_52 0 2111))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_51 1882 2117 (by decide +kernel)) (Block.ok.part holds17_52 0 2111 (by decide +kernel)))

theorem holds16_46 : Block.ok 20 data16_46 :=
  Block.pass (b := (Block.add (Block.part data17_50 1680 2319) (Block.part data17_51 0 1882))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_50 1680 2319 (by decide +kernel)) (Block.ok.part holds17_51 0 1882 (by decide +kernel)))

theorem holds16_45 : Block.ok 20 data16_45 :=
  Block.pass (b := (Block.add (Block.part data17_49 1383 2616) (Block.part data17_50 0 1680))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_49 1383 2616 (by decide +kernel)) (Block.ok.part holds17_50 0 1680 (by decide +kernel)))

theorem holds16_44 : Block.ok 20 data16_44 :=
  Block.pass (b := (Block.add (Block.part data17_48 1025 2974) (Block.part data17_49 0 1383))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_48 1025 2974 (by decide +kernel)) (Block.ok.part holds17_49 0 1383 (by decide +kernel)))

theorem holds16_43 : Block.ok 20 data16_43 :=
  Block.pass (b := (Block.add (Block.part data17_47 619 3380) (Block.part data17_48 0 1025))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_47 619 3380 (by decide +kernel)) (Block.ok.part holds17_48 0 1025 (by decide +kernel)))
