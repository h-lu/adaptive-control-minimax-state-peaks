module

public import PeakReview.Proofs.Edge16S110S007.Part00041

/-! Terminal root 16. The kernel checks every transition on 51,192 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_14 2890 945) data1_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_14 2890 945 (by decide +kernel)) holds1_15)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_13 1944 1891) (Block.part data1_14 0 2890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_13 1944 1891 (by decide +kernel)) (Block.ok.part holds1_14 0 2890 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_12 954 2880) (Block.part data1_13 0 1944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 954 2880 (by decide +kernel)) (Block.ok.part holds1_13 0 1944 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_11 20 3815) (Block.part data1_12 0 954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 20 3815 (by decide +kernel)) (Block.ok.part holds1_12 0 954 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_9 2866 969) (Block.add data1_10 (Block.part data1_11 0 20)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 2866 969 (by decide +kernel)) (Block.ok.add holds1_10 (Block.ok.part holds1_11 0 20 (by decide +kernel))))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_8 1870 1964) (Block.part data1_9 0 2866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 1870 1964 (by decide +kernel)) (Block.ok.part holds1_9 0 2866 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_7 874 2961) (Block.part data1_8 0 1870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 874 2961 (by decide +kernel)) (Block.ok.part holds1_8 0 1870 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 3785 50) (Block.add data1_6 (Block.part data1_7 0 874)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3785 50 (by decide +kernel)) (Block.ok.add holds1_6 (Block.ok.part holds1_7 0 874 (by decide +kernel))))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 2931 903) (Block.part data1_5 0 3785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2931 903 (by decide +kernel)) (Block.ok.part holds1_5 0 3785 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 2029 1806) (Block.part data1_4 0 2931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2029 1806 (by decide +kernel)) (Block.ok.part holds1_4 0 2931 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 1421 2414) (Block.part data1_3 0 2029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1421 2414 (by decide +kernel)) (Block.ok.part holds1_3 0 2029 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 721 3114) (Block.part data1_2 0 1421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 721 3114 (by decide +kernel)) (Block.ok.part holds1_2 0 1421 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 721 (by decide +kernel)))
