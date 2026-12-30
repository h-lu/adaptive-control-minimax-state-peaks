module

public import PeakReview.Proofs.Edge16S104S012.Part00006

/-! Terminal root 16. The kernel checks every transition on 165,246 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_5 2840 1158) (Block.part data10_6 0 1119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 2840 1158 (by decide +kernel)) (Block.ok.part holds10_6 0 1119 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.part data10_5 766 2074)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 766 2074 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_4 2711 1287) (Block.part data10_5 0 766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2711 1287 (by decide +kernel)) (Block.ok.part holds10_5 0 766 (by decide +kernel)))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_4 549 2162)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 549 2162 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_3 2478 1520) (Block.part data10_4 0 549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2478 1520 (by decide +kernel)) (Block.ok.part holds10_4 0 549 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_3 350 2128)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 350 2128 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_2 2214 1784) (Block.part data10_3 0 350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2214 1784 (by decide +kernel)) (Block.ok.part holds10_3 0 350 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_1 3976 22) (Block.part data10_2 0 2214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3976 22 (by decide +kernel)) (Block.ok.part holds10_2 0 2214 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 1820 2156)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1820 2156 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3756 242) (Block.part data10_1 0 1820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3756 242 (by decide +kernel)) (Block.ok.part holds10_1 0 1820 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1717 2039)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1717 2039 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1717)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1717 (by decide +kernel))

theorem holds8_31 : Block.ok 16 data8_31 :=
  Block.pass (b := (Block.part data9_22 1820 2147)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_22 1820 2147 (by decide +kernel))

theorem holds8_30 : Block.ok 16 data8_30 :=
  Block.pass (b := (Block.add (Block.part data9_21 3636 331) (Block.part data9_22 0 1820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_21 3636 331 (by decide +kernel)) (Block.ok.part holds9_22 0 1820 (by decide +kernel)))

theorem holds8_29 : Block.ok 16 data8_29 :=
  Block.pass (b := (Block.part data9_21 1276 2360)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_21 1276 2360 (by decide +kernel))

theorem holds8_28 : Block.ok 16 data8_28 :=
  Block.pass (b := (Block.add (Block.part data9_20 2663 1303) (Block.part data9_21 0 1276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_20 2663 1303 (by decide +kernel)) (Block.ok.part holds9_21 0 1276 (by decide +kernel)))

theorem holds8_27 : Block.ok 16 data8_27 :=
  Block.pass (b := (Block.add (Block.part data9_19 3822 145) (Block.part data9_20 0 2663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_19 3822 145 (by decide +kernel)) (Block.ok.part holds9_20 0 2663 (by decide +kernel)))

theorem holds8_26 : Block.ok 16 data8_26 :=
  Block.pass (b := (Block.part data9_19 888 2934)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_19 888 2934 (by decide +kernel))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.add (Block.part data9_18 2067 1899) (Block.part data9_19 0 888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 2067 1899 (by decide +kernel)) (Block.ok.part holds9_19 0 888 (by decide +kernel)))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_17 3087 880) (Block.part data9_18 0 2067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 3087 880 (by decide +kernel)) (Block.ok.part holds9_18 0 2067 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.part data9_17 40 3047)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_17 40 3047 (by decide +kernel))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.add (Block.part data9_16 957 3009) (Block.part data9_17 0 40))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 957 3009 (by decide +kernel)) (Block.ok.part holds9_17 0 40 (by decide +kernel)))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_15 1872 2095) (Block.part data9_16 0 957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 1872 2095 (by decide +kernel)) (Block.ok.part holds9_16 0 957 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_14 2810 1157) (Block.part data9_15 0 1872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 2810 1157 (by decide +kernel)) (Block.ok.part holds9_15 0 1872 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.add (Block.part data9_13 3866 100) (Block.part data9_14 0 2810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 3866 100 (by decide +kernel)) (Block.ok.part holds9_14 0 2810 (by decide +kernel)))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.part data9_13 919 2947)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_13 919 2947 (by decide +kernel))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_12 1959 2008) (Block.part data9_13 0 919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 1959 2008 (by decide +kernel)) (Block.ok.part holds9_13 0 919 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_11 3114 852) (Block.part data9_12 0 1959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 3114 852 (by decide +kernel)) (Block.ok.part holds9_12 0 1959 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.part data9_11 84 3030)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_11 84 3030 (by decide +kernel))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_10 1159 2808) (Block.part data9_11 0 84))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 1159 2808 (by decide +kernel)) (Block.ok.part holds9_11 0 84 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_9 2103 1863) (Block.part data9_10 0 1159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 2103 1863 (by decide +kernel)) (Block.ok.part holds9_10 0 1159 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_8 3095 872) (Block.part data9_9 0 2103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3095 872 (by decide +kernel)) (Block.ok.part holds9_9 0 2103 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.part data9_8 137 2958)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 137 2958 (by decide +kernel))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_7 1166 2801) (Block.part data9_8 0 137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 1166 2801 (by decide +kernel)) (Block.ok.part holds9_8 0 137 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_6 2097 1869) (Block.part data9_7 0 1166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 2097 1869 (by decide +kernel)) (Block.ok.part holds9_7 0 1166 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_5 3104 863) (Block.part data9_6 0 2097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 3104 863 (by decide +kernel)) (Block.ok.part holds9_6 0 2097 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_5 145 2959)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 145 2959 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_4 1045 2921) (Block.part data9_5 0 145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 1045 2921 (by decide +kernel)) (Block.ok.part holds9_5 0 145 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 1973 1994) (Block.part data9_4 0 1045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1973 1994 (by decide +kernel)) (Block.ok.part holds9_4 0 1045 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 3059 907) (Block.part data9_3 0 1973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 3059 907 (by decide +kernel)) (Block.ok.part holds9_3 0 1973 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_2 212 2847)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 212 2847 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 1340 2627) (Block.part data9_2 0 212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1340 2627 (by decide +kernel)) (Block.ok.part holds9_2 0 212 (by decide +kernel)))
