module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4170 1041 [Edge16.data19_1]

noncomputable def data1_0 : Block := childBatch 16 0 0 1546 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1946 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2285 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2592 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3583 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2597 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2597 2598 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3656 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 49 3656 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3128 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3128 3128 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1635 3128 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3282 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 82 3282 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 16 0 126 3282 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 2792 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 148 2792 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 164 2793 [data9_2]

noncomputable def data11_0 : Block := childBatch 16 0 0 3111 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 1202 3112 [data10_1, data10_2]

noncomputable def data12_0 : Block := childBatch 16 0 0 2814 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 2814 2814 [data11_0, data11_1]

noncomputable def data13_0 : Block := childBatch 16 0 0 2835 [data12_0, data12_1]
noncomputable def data13_1 : Block := childBatch 16 0 62 2835 [data12_1]

noncomputable def data14_0 : Block := childBatch 16 0 0 2933 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 2933 2933 [data13_0, data13_1]

noncomputable def data15_0 : Block := childBatch 16 0 0 2934 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 2934 2934 [data14_0, data14_1]

noncomputable def data16_0 : Block := childBatch 16 0 0 2702 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 2702 2703 [data15_0, data15_1]

noncomputable def data17_0 : Block := childBatch 16 0 0 3725 [data16_0, data16_1]

noncomputable def data18_0 : Block := childBatch 16 0 0 1463 [data17_0]

noncomputable def data19_0 : Block := childBatch 16 0 0 237 [data18_0]

noncomputable def data20_0 : Block := childBatch 16 0 0 45 [data19_0]

noncomputable def data21_0 : Block := childBatch 16 0 0 21 [data20_0]

noncomputable def data22_0 : Block := childBatch 16 0 0 14 [data21_0]

noncomputable def data23_0 : Block := childBatch 16 0 0 4 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 2 [data23_0]

