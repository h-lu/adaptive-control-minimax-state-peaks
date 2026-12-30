module

public import PeakReview.Proofs.Edge16S110S007.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,764 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_4 895 2537)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 895 2537 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_3 2437 1515) (Block.part data10_4 0 895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2437 1515 (by decide +kernel)) (Block.ok.part holds10_4 0 895 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_3 153 2284)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 153 2284 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_2 1773 2178) (Block.part data10_3 0 153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 1773 2178 (by decide +kernel)) (Block.ok.part holds10_3 0 153 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_1 3532 420) (Block.part data10_2 0 1773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3532 420 (by decide +kernel)) (Block.ok.part holds10_2 0 1773 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 1405 2127)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1405 2127 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3392 559) (Block.part data10_1 0 1405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3392 559 (by decide +kernel)) (Block.ok.part holds10_1 0 1405 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1631 1761)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1631 1761 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1631)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1631 (by decide +kernel))

theorem holds8_29 : Block.ok 16 data8_29 :=
  Block.pass (b := (Block.part data9_21 831 3067)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_21 831 3067 (by decide +kernel))

theorem holds8_28 : Block.ok 16 data8_28 :=
  Block.pass (b := (Block.add (Block.part data9_20 1827 2071) (Block.part data9_21 0 831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_20 1827 2071 (by decide +kernel)) (Block.ok.part holds9_21 0 831 (by decide +kernel)))

theorem holds8_27 : Block.ok 16 data8_27 :=
  Block.pass (b := (Block.add (Block.part data9_19 2798 1100) (Block.part data9_20 0 1827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_19 2798 1100 (by decide +kernel)) (Block.ok.part holds9_20 0 1827 (by decide +kernel)))

theorem holds8_26 : Block.ok 16 data8_26 :=
  Block.pass (b := (Block.add (Block.part data9_18 3619 278) (Block.part data9_19 0 2798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 3619 278 (by decide +kernel)) (Block.ok.part holds9_19 0 2798 (by decide +kernel)))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.part data9_18 509 3110)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_18 509 3110 (by decide +kernel))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_17 1446 2452) (Block.part data9_18 0 509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 1446 2452 (by decide +kernel)) (Block.ok.part holds9_18 0 509 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.add (Block.part data9_16 2401 1497) (Block.part data9_17 0 1446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 2401 1497 (by decide +kernel)) (Block.ok.part holds9_17 0 1446 (by decide +kernel)))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.add (Block.part data9_15 3372 525) (Block.part data9_16 0 2401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 3372 525 (by decide +kernel)) (Block.ok.part holds9_16 0 2401 (by decide +kernel)))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.part data9_15 482 2890)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_15 482 2890 (by decide +kernel))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_14 1643 2255) (Block.part data9_15 0 482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 1643 2255 (by decide +kernel)) (Block.ok.part holds9_15 0 482 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.add (Block.part data9_13 2734 1164) (Block.part data9_14 0 1643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 2734 1164 (by decide +kernel)) (Block.ok.part holds9_14 0 1643 (by decide +kernel)))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_12 3714 183) (Block.part data9_13 0 2734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 3714 183 (by decide +kernel)) (Block.ok.part holds9_13 0 2734 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.part data9_12 779 2935)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_12 779 2935 (by decide +kernel))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_11 1776 2122) (Block.part data9_12 0 779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 1776 2122 (by decide +kernel)) (Block.ok.part holds9_12 0 779 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_10 2794 1104) (Block.part data9_11 0 1776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 2794 1104 (by decide +kernel)) (Block.ok.part holds9_11 0 1776 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_9 3766 131) (Block.part data9_10 0 2794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 3766 131 (by decide +kernel)) (Block.ok.part holds9_10 0 2794 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.part data9_9 885 2881)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_9 885 2881 (by decide +kernel))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_8 1901 1997) (Block.part data9_9 0 885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 1901 1997 (by decide +kernel)) (Block.ok.part holds9_9 0 885 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_7 2918 980) (Block.part data9_8 0 1901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2918 980 (by decide +kernel)) (Block.ok.part holds9_8 0 1901 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_7 3 2915)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_7 3 2915 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_6 920 2977) (Block.part data9_7 0 3))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 920 2977 (by decide +kernel)) (Block.ok.part holds9_7 0 3 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_5 1871 2027) (Block.part data9_6 0 920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 1871 2027 (by decide +kernel)) (Block.ok.part holds9_6 0 920 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_4 2708 1190) (Block.part data9_5 0 1871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2708 1190 (by decide +kernel)) (Block.ok.part holds9_5 0 1871 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_3 3647 250) (Block.part data9_4 0 2708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 3647 250 (by decide +kernel)) (Block.ok.part holds9_4 0 2708 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_3 962 2685)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 962 2685 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 2216 1682) (Block.part data9_3 0 962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2216 1682 (by decide +kernel)) (Block.ok.part holds9_3 0 962 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 3627 271) (Block.part data9_2 0 2216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 3627 271 (by decide +kernel)) (Block.ok.part holds9_2 0 2216 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 966 2661)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 966 2661 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2396 1501) (Block.part data9_1 0 966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2396 1501 (by decide +kernel)) (Block.ok.part holds9_1 0 966 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2396)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2396 (by decide +kernel))

theorem holds7_32 : Block.ok 16 data7_32 :=
  Block.pass (b := (Block.part data8_29 333 3654)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_29 333 3654 (by decide +kernel))

theorem holds7_31 : Block.ok 16 data7_31 :=
  Block.pass (b := (Block.add (Block.part data8_28 607 3380) (Block.part data8_29 0 333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_28 607 3380 (by decide +kernel)) (Block.ok.part holds8_29 0 333 (by decide +kernel)))

theorem holds7_30 : Block.ok 16 data7_30 :=
  Block.pass (b := (Block.add (Block.part data8_27 843 3144) (Block.part data8_28 0 607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_27 843 3144 (by decide +kernel)) (Block.ok.part holds8_28 0 607 (by decide +kernel)))
