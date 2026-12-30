module

public import PeakReview.Proofs.Edge16S111.Part00027

/-! Terminal root 16. The kernel checks every transition on 168,259 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S111
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_7 857 3129) (Block.part data24_8 0 577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 857 3129 (by decide +kernel)) (Block.ok.part holds24_8 0 577 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_6 1146 2841) (Block.part data24_7 0 857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 1146 2841 (by decide +kernel)) (Block.ok.part holds24_7 0 857 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 1536 2450) (Block.part data24_6 0 1146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1536 2450 (by decide +kernel)) (Block.ok.part holds24_6 0 1146 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 1873 2113) (Block.part data24_5 0 1536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1873 2113 (by decide +kernel)) (Block.ok.part holds24_5 0 1536 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 2303 1684) (Block.part data24_4 0 1873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 2303 1684 (by decide +kernel)) (Block.ok.part holds24_4 0 1873 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 2727 1259) (Block.part data24_3 0 2303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 2727 1259 (by decide +kernel)) (Block.ok.part holds24_3 0 2303 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 3145 841) (Block.part data24_2 0 2727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3145 841 (by decide +kernel)) (Block.ok.part holds24_2 0 2727 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3511 475) (Block.part data24_1 0 3145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3511 475 (by decide +kernel)) (Block.ok.part holds24_1 0 3145 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3511)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3511 (by decide +kernel))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.part data23_32 1876 2151)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_32 1876 2151 (by decide +kernel))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_31 3370 657) (Block.part data23_32 0 1876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 3370 657 (by decide +kernel)) (Block.ok.part holds23_32 0 1876 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.part data23_31 833 2537)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_31 833 2537 (by decide +kernel))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_30 2210 1817) (Block.part data23_31 0 833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 2210 1817 (by decide +kernel)) (Block.ok.part holds23_31 0 833 (by decide +kernel)))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_29 3389 637) (Block.part data23_30 0 2210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 3389 637 (by decide +kernel)) (Block.ok.part holds23_30 0 2210 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.part data23_29 251 3138)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_29 251 3138 (by decide +kernel))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_28 1305 2722) (Block.part data23_29 0 251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 1305 2722 (by decide +kernel)) (Block.ok.part holds23_29 0 251 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_27 2113 1914) (Block.part data23_28 0 1305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 2113 1914 (by decide +kernel)) (Block.ok.part holds23_28 0 1305 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_26 3397 630) (Block.part data23_27 0 2113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 3397 630 (by decide +kernel)) (Block.ok.part holds23_27 0 2113 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.part data23_26 811 2586)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_26 811 2586 (by decide +kernel))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_25 1807 2219) (Block.part data23_26 0 811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 1807 2219 (by decide +kernel)) (Block.ok.part holds23_26 0 811 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_24 2699 1328) (Block.part data23_25 0 1807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 2699 1328 (by decide +kernel)) (Block.ok.part holds23_25 0 1807 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_23 3280 747) (Block.part data23_24 0 2699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 3280 747 (by decide +kernel)) (Block.ok.part holds23_24 0 2699 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_22 3824 202) (Block.part data23_23 0 3280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 3824 202 (by decide +kernel)) (Block.ok.part holds23_23 0 3280 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.part data23_22 44 3780)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_22 44 3780 (by decide +kernel))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_21 408 3619) (Block.part data23_22 0 44))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 408 3619 (by decide +kernel)) (Block.ok.part holds23_22 0 44 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_20 811 3216) (Block.part data23_21 0 408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 811 3216 (by decide +kernel)) (Block.ok.part holds23_21 0 408 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_19 1224 2803) (Block.part data23_20 0 811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 1224 2803 (by decide +kernel)) (Block.ok.part holds23_20 0 811 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_18 1478 2548) (Block.part data23_19 0 1224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 1478 2548 (by decide +kernel)) (Block.ok.part holds23_19 0 1224 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_17 1856 2171) (Block.part data23_18 0 1478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 1856 2171 (by decide +kernel)) (Block.ok.part holds23_18 0 1478 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_16 1992 2035) (Block.part data23_17 0 1856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 1992 2035 (by decide +kernel)) (Block.ok.part holds23_17 0 1856 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_15 2190 1837) (Block.part data23_16 0 1992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 2190 1837 (by decide +kernel)) (Block.ok.part holds23_16 0 1992 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_14 2569 1457) (Block.part data23_15 0 2190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 2569 1457 (by decide +kernel)) (Block.ok.part holds23_15 0 2190 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_13 3175 852) (Block.part data23_14 0 2569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 3175 852 (by decide +kernel)) (Block.ok.part holds23_14 0 2569 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_12 3454 573) (Block.part data23_13 0 3175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 3454 573 (by decide +kernel)) (Block.ok.part holds23_13 0 3175 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_11 3606 420) (Block.part data23_12 0 3454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 3606 420 (by decide +kernel)) (Block.ok.part holds23_12 0 3454 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_10 3865 162) (Block.part data23_11 0 3606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 3865 162 (by decide +kernel)) (Block.ok.part holds23_11 0 3606 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.part data23_10 244 3621)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_10 244 3621 (by decide +kernel))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_9 516 3511) (Block.part data23_10 0 244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 516 3511 (by decide +kernel)) (Block.ok.part holds23_10 0 244 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_8 899 3128) (Block.part data23_9 0 516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 899 3128 (by decide +kernel)) (Block.ok.part holds23_9 0 516 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_7 1259 2767) (Block.part data23_8 0 899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 1259 2767 (by decide +kernel)) (Block.ok.part holds23_8 0 899 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 1634 2393) (Block.part data23_7 0 1259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 1634 2393 (by decide +kernel)) (Block.ok.part holds23_7 0 1259 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 1932 2095) (Block.part data23_6 0 1634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 1932 2095 (by decide +kernel)) (Block.ok.part holds23_6 0 1634 (by decide +kernel)))
