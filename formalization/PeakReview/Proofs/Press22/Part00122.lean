module

public import PeakReview.Proofs.Press22.Part00116

/-! Terminal root 22. The kernel checks every transition on 145,042 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds26_42 : Block.ok 22 data26_42 :=
  Block.pass (b := (Block.add (Block.part data27_53 340 3723) (Block.part data27_54 0 1361))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_53 340 3723 (by decide +kernel)) (Block.ok.part holds27_54 0 1361 (by decide +kernel)))

theorem holds26_41 : Block.ok 22 data26_41 :=
  Block.pass (b := (Block.add (Block.part data27_51 3256 806) (Block.add data27_52 (Block.part data27_53 0 340)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_51 3256 806 (by decide +kernel)) (Block.ok.add holds27_52 (Block.ok.part holds27_53 0 340 (by decide +kernel))))

theorem holds26_40 : Block.ok 22 data26_40 :=
  Block.pass (b := (Block.add (Block.part data27_50 2042 2020) (Block.part data27_51 0 3256))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_50 2042 2020 (by decide +kernel)) (Block.ok.part holds27_51 0 3256 (by decide +kernel)))

theorem holds26_39 : Block.ok 22 data26_39 :=
  Block.pass (b := (Block.add (Block.part data27_49 730 3333) (Block.part data27_50 0 2042))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_49 730 3333 (by decide +kernel)) (Block.ok.part holds27_50 0 2042 (by decide +kernel)))

theorem holds26_38 : Block.ok 22 data26_38 :=
  Block.pass (b := (Block.add (Block.part data27_47 3746 316) (Block.add data27_48 (Block.part data27_49 0 730)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_47 3746 316 (by decide +kernel)) (Block.ok.add holds27_48 (Block.ok.part holds27_49 0 730 (by decide +kernel))))

theorem holds26_37 : Block.ok 22 data26_37 :=
  Block.pass (b := (Block.add (Block.part data27_46 2729 1333) (Block.part data27_47 0 3746))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_46 2729 1333 (by decide +kernel)) (Block.ok.part holds27_47 0 3746 (by decide +kernel)))

theorem holds26_36 : Block.ok 22 data26_36 :=
  Block.pass (b := (Block.add (Block.part data27_45 1722 2340) (Block.part data27_46 0 2729))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_45 1722 2340 (by decide +kernel)) (Block.ok.part holds27_46 0 2729 (by decide +kernel)))

theorem holds26_35 : Block.ok 22 data26_35 :=
  Block.pass (b := (Block.add (Block.part data27_44 881 3182) (Block.part data27_45 0 1722))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_44 881 3182 (by decide +kernel)) (Block.ok.part holds27_45 0 1722 (by decide +kernel)))

theorem holds26_34 : Block.ok 22 data26_34 :=
  Block.pass (b := (Block.add (Block.part data27_42 3915 147) (Block.add data27_43 (Block.part data27_44 0 881)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_42 3915 147 (by decide +kernel)) (Block.ok.add holds27_43 (Block.ok.part holds27_44 0 881 (by decide +kernel))))

theorem holds26_33 : Block.ok 22 data26_33 :=
  Block.pass (b := (Block.add (Block.part data27_41 2943 1119) (Block.part data27_42 0 3915))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_41 2943 1119 (by decide +kernel)) (Block.ok.part holds27_42 0 3915 (by decide +kernel)))

theorem holds26_32 : Block.ok 22 data26_32 :=
  Block.pass (b := (Block.add (Block.part data27_40 1933 2130) (Block.part data27_41 0 2943))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_40 1933 2130 (by decide +kernel)) (Block.ok.part holds27_41 0 2943 (by decide +kernel)))

theorem holds26_31 : Block.ok 22 data26_31 :=
  Block.pass (b := (Block.add (Block.part data27_39 961 3101) (Block.part data27_40 0 1933))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_39 961 3101 (by decide +kernel)) (Block.ok.part holds27_40 0 1933 (by decide +kernel)))

theorem holds26_30 : Block.ok 22 data26_30 :=
  Block.pass (b := (Block.add (Block.part data27_38 6 4056) (Block.part data27_39 0 961))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_38 6 4056 (by decide +kernel)) (Block.ok.part holds27_39 0 961 (by decide +kernel)))

theorem holds26_29 : Block.ok 22 data26_29 :=
  Block.pass (b := (Block.add (Block.part data27_36 3158 904) (Block.add data27_37 (Block.part data27_38 0 6)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_36 3158 904 (by decide +kernel)) (Block.ok.add holds27_37 (Block.ok.part holds27_38 0 6 (by decide +kernel))))

theorem holds26_28 : Block.ok 22 data26_28 :=
  Block.pass (b := (Block.add (Block.part data27_35 2162 1901) (Block.part data27_36 0 3158))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_35 2162 1901 (by decide +kernel)) (Block.ok.part holds27_36 0 3158 (by decide +kernel)))

theorem holds26_27 : Block.ok 22 data26_27 :=
  Block.pass (b := (Block.add (Block.part data27_34 989 3073) (Block.part data27_35 0 2162))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_34 989 3073 (by decide +kernel)) (Block.ok.part holds27_35 0 2162 (by decide +kernel)))

theorem holds26_26 : Block.ok 22 data26_26 :=
  Block.pass (b := (Block.add (Block.part data27_32 3839 223) (Block.add data27_33 (Block.part data27_34 0 989)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_32 3839 223 (by decide +kernel)) (Block.ok.add holds27_33 (Block.ok.part holds27_34 0 989 (by decide +kernel))))

theorem holds26_25 : Block.ok 22 data26_25 :=
  Block.pass (b := (Block.add (Block.part data27_31 2652 1411) (Block.part data27_32 0 3839))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_31 2652 1411 (by decide +kernel)) (Block.ok.part holds27_32 0 3839 (by decide +kernel)))

theorem holds26_24 : Block.ok 22 data26_24 :=
  Block.pass (b := (Block.add (Block.part data27_30 1557 2505) (Block.part data27_31 0 2652))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_30 1557 2505 (by decide +kernel)) (Block.ok.part holds27_31 0 2652 (by decide +kernel)))

theorem holds26_23 : Block.ok 22 data26_23 :=
  Block.pass (b := (Block.add (Block.part data27_29 335 3727) (Block.part data27_30 0 1557))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_29 335 3727 (by decide +kernel)) (Block.ok.part holds27_30 0 1557 (by decide +kernel)))

theorem holds26_22 : Block.ok 22 data26_22 :=
  Block.pass (b := (Block.add (Block.part data27_27 3334 728) (Block.add data27_28 (Block.part data27_29 0 335)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_27 3334 728 (by decide +kernel)) (Block.ok.add holds27_28 (Block.ok.part holds27_29 0 335 (by decide +kernel))))

theorem holds26_21 : Block.ok 22 data26_21 :=
  Block.pass (b := (Block.add (Block.part data27_26 2222 1841) (Block.part data27_27 0 3334))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_26 2222 1841 (by decide +kernel)) (Block.ok.part holds27_27 0 3334 (by decide +kernel)))

theorem holds26_20 : Block.ok 22 data26_20 :=
  Block.pass (b := (Block.add (Block.part data27_25 899 3163) (Block.part data27_26 0 2222))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_25 899 3163 (by decide +kernel)) (Block.ok.part holds27_26 0 2222 (by decide +kernel)))

theorem holds26_19 : Block.ok 22 data26_19 :=
  Block.pass (b := (Block.add (Block.part data27_23 3852 210) (Block.add data27_24 (Block.part data27_25 0 899)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_23 3852 210 (by decide +kernel)) (Block.ok.add holds27_24 (Block.ok.part holds27_25 0 899 (by decide +kernel))))

theorem holds26_18 : Block.ok 22 data26_18 :=
  Block.pass (b := (Block.add (Block.part data27_22 2631 1432) (Block.part data27_23 0 3852))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_22 2631 1432 (by decide +kernel)) (Block.ok.part holds27_23 0 3852 (by decide +kernel)))

theorem holds26_17 : Block.ok 22 data26_17 :=
  Block.pass (b := (Block.add (Block.part data27_21 1430 2632) (Block.part data27_22 0 2631))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_21 1430 2632 (by decide +kernel)) (Block.ok.part holds27_22 0 2631 (by decide +kernel)))

theorem holds26_16 : Block.ok 22 data26_16 :=
  Block.pass (b := (Block.add (Block.part data27_20 321 3741) (Block.part data27_21 0 1430))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_20 321 3741 (by decide +kernel)) (Block.ok.part holds27_21 0 1430 (by decide +kernel)))

theorem holds26_15 : Block.ok 22 data26_15 :=
  Block.pass (b := (Block.add (Block.part data27_18 3305 757) (Block.add data27_19 (Block.part data27_20 0 321)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_18 3305 757 (by decide +kernel)) (Block.ok.add holds27_19 (Block.ok.part holds27_20 0 321 (by decide +kernel))))

theorem holds26_14 : Block.ok 22 data26_14 :=
  Block.pass (b := (Block.add (Block.part data27_17 2204 1859) (Block.part data27_18 0 3305))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_17 2204 1859 (by decide +kernel)) (Block.ok.part holds27_18 0 3305 (by decide +kernel)))

theorem holds26_13 : Block.ok 22 data26_13 :=
  Block.pass (b := (Block.add (Block.part data27_16 986 3076) (Block.part data27_17 0 2204))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_16 986 3076 (by decide +kernel)) (Block.ok.part holds27_17 0 2204 (by decide +kernel)))

theorem holds26_12 : Block.ok 22 data26_12 :=
  Block.pass (b := (Block.add (Block.part data27_14 3826 236) (Block.add data27_15 (Block.part data27_16 0 986)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_14 3826 236 (by decide +kernel)) (Block.ok.add holds27_15 (Block.ok.part holds27_16 0 986 (by decide +kernel))))

theorem holds26_11 : Block.ok 22 data26_11 :=
  Block.pass (b := (Block.add (Block.part data27_13 2490 1573) (Block.part data27_14 0 3826))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_13 2490 1573 (by decide +kernel)) (Block.ok.part holds27_14 0 3826 (by decide +kernel)))

theorem holds26_10 : Block.ok 22 data26_10 :=
  Block.pass (b := (Block.add (Block.part data27_12 1267 2795) (Block.part data27_13 0 2490))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_12 1267 2795 (by decide +kernel)) (Block.ok.part holds27_13 0 2490 (by decide +kernel)))

theorem holds26_9 : Block.ok 22 data26_9 :=
  Block.pass (b := (Block.add (Block.part data27_11 119 3943) (Block.part data27_12 0 1267))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_11 119 3943 (by decide +kernel)) (Block.ok.part holds27_12 0 1267 (by decide +kernel)))

theorem holds26_8 : Block.ok 22 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_9 3093 969) (Block.add data27_10 (Block.part data27_11 0 119)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_9 3093 969 (by decide +kernel)) (Block.ok.add holds27_10 (Block.ok.part holds27_11 0 119 (by decide +kernel))))

theorem holds26_7 : Block.ok 22 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_8 2022 2041) (Block.part data27_9 0 3093))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 2022 2041 (by decide +kernel)) (Block.ok.part holds27_9 0 3093 (by decide +kernel)))
