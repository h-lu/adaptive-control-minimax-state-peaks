module

public import PeakReview.Proofs.Edge20S013.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S013S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 0 3987 [Edge20S013.data22_0, Edge20S013.data22_1]
noncomputable def data0_1 : Block := childBatch 20 0 527 3988 [Edge20S013.data22_1, Edge20S013.data22_2]
noncomputable def data0_2 : Block := childBatch 20 0 1266 3987 [Edge20S013.data22_2, Edge20S013.data22_3, Edge20S013.data22_4]
noncomputable def data0_3 : Block := childBatch 20 0 143 3988 [Edge20S013.data22_4, Edge20S013.data22_5]
noncomputable def data0_4 : Block := childBatch 20 0 1512 3987 [Edge20S013.data22_5, Edge20S013.data22_6]
noncomputable def data0_5 : Block := childBatch 20 0 2546 3988 [Edge20S013.data22_6, Edge20S013.data22_7, Edge20S013.data22_8]
noncomputable def data0_6 : Block := childBatch 20 0 185 3987 [Edge20S013.data22_8, Edge20S013.data22_9]
noncomputable def data0_7 : Block := childBatch 20 0 587 3988 [Edge20S013.data22_9, Edge20S013.data22_10]

noncomputable def data1_0 : Block := childBatch 20 0 0 3770 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 20 0 1096 3771 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 20 0 2075 3770 [data0_2, data0_3, data0_4]
noncomputable def data1_3 : Block := childBatch 20 0 1404 3771 [data0_4, data0_5]
noncomputable def data1_4 : Block := childBatch 20 0 2346 3770 [data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 20 0 3350 3771 [data0_6, data0_7]

noncomputable def data2_0 : Block := childBatch 20 0 0 3076 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 20 0 1152 3076 [data1_1, data1_2, data1_3]
noncomputable def data2_2 : Block := childBatch 20 0 1044 3076 [data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 20 0 2128 3077 [data1_4, data1_5]

noncomputable def data3_0 : Block := childBatch 20 0 0 2577 [data2_0, data2_1, data2_2]
noncomputable def data3_1 : Block := childBatch 20 0 370 2577 [data2_2, data2_3]

noncomputable def data4_0 : Block := childBatch 20 0 0 1332 [data3_0, data3_1]

noncomputable def data5_0 : Block := childBatch 20 0 0 131 [data4_0]

noncomputable def data6_0 : Block := childBatch 20 0 0 3 [data5_0]

