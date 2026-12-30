module

public import PeakReview.Proofs.Edge16S083.Part00013

/-! Terminal root 16. The kernel checks every transition on 166,944 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S083
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 2282 1741) (Block.part data20_5 0 1902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 2282 1741 (by decide +kernel)) (Block.ok.part holds20_5 0 1902 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 2838 1184) (Block.part data20_4 0 2282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2838 1184 (by decide +kernel)) (Block.ok.part holds20_4 0 2282 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 3237 785) (Block.part data20_3 0 2838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 3237 785 (by decide +kernel)) (Block.ok.part holds20_3 0 2838 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 3609 413) (Block.part data20_2 0 3237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3609 413 (by decide +kernel)) (Block.ok.part holds20_2 0 3237 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3858 164) (Block.part data20_1 0 3609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3858 164 (by decide +kernel)) (Block.ok.part holds20_1 0 3609 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3858)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3858 (by decide +kernel))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_28 3562 424) data19_29)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 3562 424 (by decide +kernel)) holds19_29)

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_27 3076 911) (Block.part data19_28 0 3562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 3076 911 (by decide +kernel)) (Block.ok.part holds19_28 0 3562 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_26 2750 1236) (Block.part data19_27 0 3076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 2750 1236 (by decide +kernel)) (Block.ok.part holds19_27 0 3076 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_25 2451 1535) (Block.part data19_26 0 2750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 2451 1535 (by decide +kernel)) (Block.ok.part holds19_26 0 2750 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_24 2043 1944) (Block.part data19_25 0 2451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 2043 1944 (by decide +kernel)) (Block.ok.part holds19_25 0 2451 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_23 1639 2347) (Block.part data19_24 0 2043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 1639 2347 (by decide +kernel)) (Block.ok.part holds19_24 0 2043 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_22 1204 2782) (Block.part data19_23 0 1639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 1204 2782 (by decide +kernel)) (Block.ok.part holds19_23 0 1639 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_21 802 3185) (Block.part data19_22 0 1204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 802 3185 (by decide +kernel)) (Block.ok.part holds19_22 0 1204 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_20 365 3621) (Block.part data19_21 0 802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 365 3621 (by decide +kernel)) (Block.ok.part holds19_21 0 802 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_18 3837 149) (Block.add data19_19 (Block.part data19_20 0 365)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 3837 149 (by decide +kernel)) (Block.ok.add holds19_19 (Block.ok.part holds19_20 0 365 (by decide +kernel))))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_17 3280 706) (Block.part data19_18 0 3837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 3280 706 (by decide +kernel)) (Block.ok.part holds19_18 0 3837 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_16 2699 1288) (Block.part data19_17 0 3280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 2699 1288 (by decide +kernel)) (Block.ok.part holds19_17 0 3280 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_15 2117 1869) (Block.part data19_16 0 2699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 2117 1869 (by decide +kernel)) (Block.ok.part holds19_16 0 2699 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_14 1548 2438) (Block.part data19_15 0 2117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 1548 2438 (by decide +kernel)) (Block.ok.part holds19_15 0 2117 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_13 894 3093) (Block.part data19_14 0 1548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 894 3093 (by decide +kernel)) (Block.ok.part holds19_14 0 1548 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_12 310 3676) (Block.part data19_13 0 894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 310 3676 (by decide +kernel)) (Block.ok.part holds19_13 0 894 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_10 3649 338) (Block.add data19_11 (Block.part data19_12 0 310)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3649 338 (by decide +kernel)) (Block.ok.add holds19_11 (Block.ok.part holds19_12 0 310 (by decide +kernel))))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_9 3123 863) (Block.part data19_10 0 3649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3123 863 (by decide +kernel)) (Block.ok.part holds19_10 0 3649 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 2650 1337) (Block.part data19_9 0 3123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2650 1337 (by decide +kernel)) (Block.ok.part holds19_9 0 3123 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 2153 1833) (Block.part data19_8 0 2650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 2153 1833 (by decide +kernel)) (Block.ok.part holds19_8 0 2650 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 1825 2161) (Block.part data19_7 0 2153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1825 2161 (by decide +kernel)) (Block.ok.part holds19_7 0 2153 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 1483 2504) (Block.part data19_6 0 1825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1483 2504 (by decide +kernel)) (Block.ok.part holds19_6 0 1825 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 1296 2690) (Block.part data19_5 0 1483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1296 2690 (by decide +kernel)) (Block.ok.part holds19_5 0 1483 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 893 3093) (Block.part data19_4 0 1296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 893 3093 (by decide +kernel)) (Block.ok.part holds19_4 0 1296 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 575 3412) (Block.part data19_3 0 893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 575 3412 (by decide +kernel)) (Block.ok.part holds19_3 0 893 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 307 3679) (Block.part data19_2 0 575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 307 3679 (by decide +kernel)) (Block.ok.part holds19_2 0 575 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 307 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_25 3084 883) data18_26)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 3084 883 (by decide +kernel)) holds18_26)

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_24 2054 1913) (Block.part data18_25 0 3084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 2054 1913 (by decide +kernel)) (Block.ok.part holds18_25 0 3084 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_23 1061 2907) (Block.part data18_24 0 2054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 1061 2907 (by decide +kernel)) (Block.ok.part holds18_24 0 2054 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_21 3919 48) (Block.add data18_22 (Block.part data18_23 0 1061)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 3919 48 (by decide +kernel)) (Block.ok.add holds18_22 (Block.ok.part holds18_23 0 1061 (by decide +kernel))))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_20 2894 1074) (Block.part data18_21 0 3919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 2894 1074 (by decide +kernel)) (Block.ok.part holds18_21 0 3919 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_19 1711 2256) (Block.part data18_20 0 2894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 1711 2256 (by decide +kernel)) (Block.ok.part holds18_20 0 2894 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_18 450 3517) (Block.part data18_19 0 1711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 450 3517 (by decide +kernel)) (Block.ok.part holds18_19 0 1711 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_16 3123 844) (Block.add data18_17 (Block.part data18_18 0 450)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 3123 844 (by decide +kernel)) (Block.ok.add holds18_17 (Block.ok.part holds18_18 0 450 (by decide +kernel))))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_15 1746 2221) (Block.part data18_16 0 3123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 1746 2221 (by decide +kernel)) (Block.ok.part holds18_16 0 3123 (by decide +kernel)))
