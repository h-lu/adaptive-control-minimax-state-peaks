module

public import PeakReview.Proofs.Face17.Part00020

/-! Terminal root 17. The kernel checks every transition on 149,043 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face17
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds31_12 : Block.ok 17 data31_12 :=
  Block.pass (b := (Block.add (Block.part data32_10 2244 1330) (Block.part data32_11 0 2019))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_10 2244 1330 (by decide +kernel)) (Block.ok.part holds32_11 0 2019 (by decide +kernel)))

theorem holds31_11 : Block.ok 17 data31_11 :=
  Block.pass (b := (Block.add (Block.part data32_9 2322 1252) (Block.part data32_10 0 2244))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_9 2322 1252 (by decide +kernel)) (Block.ok.part holds32_10 0 2244 (by decide +kernel)))

theorem holds31_10 : Block.ok 17 data31_10 :=
  Block.pass (b := (Block.add (Block.part data32_8 2329 1244) (Block.part data32_9 0 2322))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_8 2329 1244 (by decide +kernel)) (Block.ok.part holds32_9 0 2322 (by decide +kernel)))

theorem holds31_9 : Block.ok 17 data31_9 :=
  Block.pass (b := (Block.add (Block.part data32_7 2234 1340) (Block.part data32_8 0 2329))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_7 2234 1340 (by decide +kernel)) (Block.ok.part holds32_8 0 2329 (by decide +kernel)))

theorem holds31_8 : Block.ok 17 data31_8 :=
  Block.pass (b := (Block.add (Block.part data32_6 2432 1142) (Block.part data32_7 0 2234))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_6 2432 1142 (by decide +kernel)) (Block.ok.part holds32_7 0 2234 (by decide +kernel)))

theorem holds31_7 : Block.ok 17 data31_7 :=
  Block.pass (b := (Block.add (Block.part data32_5 3094 480) (Block.part data32_6 0 2432))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_5 3094 480 (by decide +kernel)) (Block.ok.part holds32_6 0 2432 (by decide +kernel)))

theorem holds31_6 : Block.ok 17 data31_6 :=
  Block.pass (b := (Block.part data32_5 354 2740)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_5 354 2740 (by decide +kernel))

theorem holds31_5 : Block.ok 17 data31_5 :=
  Block.pass (b := (Block.add (Block.part data32_4 1048 2525) (Block.part data32_5 0 354))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_4 1048 2525 (by decide +kernel)) (Block.ok.part holds32_5 0 354 (by decide +kernel)))

theorem holds31_4 : Block.ok 17 data31_4 :=
  Block.pass (b := (Block.add (Block.part data32_3 1594 1980) (Block.part data32_4 0 1048))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_3 1594 1980 (by decide +kernel)) (Block.ok.part holds32_4 0 1048 (by decide +kernel)))

theorem holds31_3 : Block.ok 17 data31_3 :=
  Block.pass (b := (Block.add (Block.part data32_2 2017 1557) (Block.part data32_3 0 1594))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_2 2017 1557 (by decide +kernel)) (Block.ok.part holds32_3 0 1594 (by decide +kernel)))

theorem holds31_2 : Block.ok 17 data31_2 :=
  Block.pass (b := (Block.add (Block.part data32_1 2361 1213) (Block.part data32_2 0 2017))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_1 2361 1213 (by decide +kernel)) (Block.ok.part holds32_2 0 2017 (by decide +kernel)))

theorem holds31_1 : Block.ok 17 data31_1 :=
  Block.pass (b := (Block.add (Block.part data32_0 2766 807) (Block.part data32_1 0 2361))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_0 2766 807 (by decide +kernel)) (Block.ok.part holds32_1 0 2361 (by decide +kernel)))

theorem holds31_0 : Block.ok 17 data31_0 :=
  Block.pass (b := (Block.part data32_0 0 2766)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_0 0 2766 (by decide +kernel))

theorem holds30_26 : Block.ok 17 data30_26 :=
  Block.pass (b := (Block.part data31_22 1180 2401)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_22 1180 2401 (by decide +kernel))

theorem holds30_25 : Block.ok 17 data30_25 :=
  Block.pass (b := (Block.add (Block.part data31_21 1884 1696) (Block.part data31_22 0 1180))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_21 1884 1696 (by decide +kernel)) (Block.ok.part holds31_22 0 1180 (by decide +kernel)))

theorem holds30_24 : Block.ok 17 data30_24 :=
  Block.pass (b := (Block.add (Block.part data31_20 2350 1230) (Block.part data31_21 0 1884))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_20 2350 1230 (by decide +kernel)) (Block.ok.part holds31_21 0 1884 (by decide +kernel)))

theorem holds30_23 : Block.ok 17 data30_23 :=
  Block.pass (b := (Block.add (Block.part data31_19 2501 1080) (Block.part data31_20 0 2350))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_19 2501 1080 (by decide +kernel)) (Block.ok.part holds31_20 0 2350 (by decide +kernel)))

theorem holds30_22 : Block.ok 17 data30_22 :=
  Block.pass (b := (Block.add (Block.part data31_18 2697 883) (Block.part data31_19 0 2501))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_18 2697 883 (by decide +kernel)) (Block.ok.part holds31_19 0 2501 (by decide +kernel)))

theorem holds30_21 : Block.ok 17 data30_21 :=
  Block.pass (b := (Block.add (Block.part data31_17 2799 781) (Block.part data31_18 0 2697))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_17 2799 781 (by decide +kernel)) (Block.ok.part holds31_18 0 2697 (by decide +kernel)))

theorem holds30_20 : Block.ok 17 data30_20 :=
  Block.pass (b := (Block.add (Block.part data31_16 2907 673) (Block.part data31_17 0 2799))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_16 2907 673 (by decide +kernel)) (Block.ok.part holds31_17 0 2799 (by decide +kernel)))

theorem holds30_19 : Block.ok 17 data30_19 :=
  Block.pass (b := (Block.add (Block.part data31_15 3426 155) (Block.part data31_16 0 2907))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_15 3426 155 (by decide +kernel)) (Block.ok.part holds31_16 0 2907 (by decide +kernel)))

theorem holds30_18 : Block.ok 17 data30_18 :=
  Block.pass (b := (Block.part data31_15 654 2772)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_15 654 2772 (by decide +kernel))

theorem holds30_17 : Block.ok 17 data30_17 :=
  Block.pass (b := (Block.add (Block.part data31_14 1250 2330) (Block.part data31_15 0 654))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_14 1250 2330 (by decide +kernel)) (Block.ok.part holds31_15 0 654 (by decide +kernel)))

theorem holds30_16 : Block.ok 17 data30_16 :=
  Block.pass (b := (Block.add (Block.part data31_13 1635 1945) (Block.part data31_14 0 1250))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_13 1635 1945 (by decide +kernel)) (Block.ok.part holds31_14 0 1250 (by decide +kernel)))

theorem holds30_15 : Block.ok 17 data30_15 :=
  Block.pass (b := (Block.add (Block.part data31_12 1833 1747) (Block.part data31_13 0 1635))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_12 1833 1747 (by decide +kernel)) (Block.ok.part holds31_13 0 1635 (by decide +kernel)))

theorem holds30_14 : Block.ok 17 data30_14 :=
  Block.pass (b := (Block.add (Block.part data31_11 1949 1632) (Block.part data31_12 0 1833))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_11 1949 1632 (by decide +kernel)) (Block.ok.part holds31_12 0 1833 (by decide +kernel)))

theorem holds30_13 : Block.ok 17 data30_13 :=
  Block.pass (b := (Block.add (Block.part data31_10 2063 1517) (Block.part data31_11 0 1949))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_10 2063 1517 (by decide +kernel)) (Block.ok.part holds31_11 0 1949 (by decide +kernel)))

theorem holds30_12 : Block.ok 17 data30_12 :=
  Block.pass (b := (Block.add (Block.part data31_9 2265 1315) (Block.part data31_10 0 2063))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_9 2265 1315 (by decide +kernel)) (Block.ok.part holds31_10 0 2063 (by decide +kernel)))

theorem holds30_11 : Block.ok 17 data30_11 :=
  Block.pass (b := (Block.add (Block.part data31_8 2240 1340) (Block.part data31_9 0 2265))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_8 2240 1340 (by decide +kernel)) (Block.ok.part holds31_9 0 2265 (by decide +kernel)))

theorem holds30_10 : Block.ok 17 data30_10 :=
  Block.pass (b := (Block.add (Block.part data31_7 2696 885) (Block.part data31_8 0 2240))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_7 2696 885 (by decide +kernel)) (Block.ok.part holds31_8 0 2240 (by decide +kernel)))

theorem holds30_9 : Block.ok 17 data30_9 :=
  Block.pass (b := (Block.part data31_7 510 2186)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_7 510 2186 (by decide +kernel))

theorem holds30_8 : Block.ok 17 data30_8 :=
  Block.pass (b := (Block.add (Block.part data31_6 1791 1789) (Block.part data31_7 0 510))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_6 1791 1789 (by decide +kernel)) (Block.ok.part holds31_7 0 510 (by decide +kernel)))

theorem holds30_7 : Block.ok 17 data30_7 :=
  Block.pass (b := (Block.add (Block.part data31_5 2879 701) (Block.part data31_6 0 1791))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_5 2879 701 (by decide +kernel)) (Block.ok.part holds31_6 0 1791 (by decide +kernel)))

theorem holds30_6 : Block.ok 17 data30_6 :=
  Block.pass (b := (Block.part data31_5 129 2750)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_5 129 2750 (by decide +kernel))

theorem holds30_5 : Block.ok 17 data30_5 :=
  Block.pass (b := (Block.add (Block.part data31_4 692 2888) (Block.part data31_5 0 129))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_4 692 2888 (by decide +kernel)) (Block.ok.part holds31_5 0 129 (by decide +kernel)))

theorem holds30_4 : Block.ok 17 data30_4 :=
  Block.pass (b := (Block.add (Block.part data31_3 817 2764) (Block.part data31_4 0 692))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_3 817 2764 (by decide +kernel)) (Block.ok.part holds31_4 0 692 (by decide +kernel)))

theorem holds30_3 : Block.ok 17 data30_3 :=
  Block.pass (b := (Block.add (Block.part data31_2 997 2583) (Block.part data31_3 0 817))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_2 997 2583 (by decide +kernel)) (Block.ok.part holds31_3 0 817 (by decide +kernel)))

theorem holds30_2 : Block.ok 17 data30_2 :=
  Block.pass (b := (Block.add (Block.part data31_1 1384 2196) (Block.part data31_2 0 997))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_1 1384 2196 (by decide +kernel)) (Block.ok.part holds31_2 0 997 (by decide +kernel)))

theorem holds30_1 : Block.ok 17 data30_1 :=
  Block.pass (b := (Block.add (Block.part data31_0 2066 1514) (Block.part data31_1 0 1384))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_0 2066 1514 (by decide +kernel)) (Block.ok.part holds31_1 0 1384 (by decide +kernel)))

theorem holds30_0 : Block.ok 17 data30_0 :=
  Block.pass (b := (Block.part data31_0 0 2066)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 0 2066 (by decide +kernel))

theorem holds29_31 : Block.ok 17 data29_31 :=
  Block.pass (b := (Block.part data30_26 636 2898)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_26 636 2898 (by decide +kernel))

theorem holds29_30 : Block.ok 17 data29_30 :=
  Block.pass (b := (Block.add (Block.part data30_25 989 2544) (Block.part data30_26 0 636))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_25 989 2544 (by decide +kernel)) (Block.ok.part holds30_26 0 636 (by decide +kernel)))
