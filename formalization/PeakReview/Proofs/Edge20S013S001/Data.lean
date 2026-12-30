module

public import PeakReview.Proofs.Edge20S013.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S013S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 739 3987 [Edge20S013.data22_10, Edge20S013.data22_11]
noncomputable def data0_1 : Block := childBatch 20 0 917 3988 [Edge20S013.data22_11, Edge20S013.data22_12]
noncomputable def data0_2 : Block := childBatch 20 0 1313 3987 [Edge20S013.data22_12, Edge20S013.data22_13]
noncomputable def data0_3 : Block := childBatch 20 0 2536 3988 [Edge20S013.data22_13, Edge20S013.data22_14, Edge20S013.data22_15]
noncomputable def data0_4 : Block := childBatch 20 0 1059 3987 [Edge20S013.data22_15, Edge20S013.data22_16]
noncomputable def data0_5 : Block := childBatch 20 0 2148 3988 [Edge20S013.data22_16, Edge20S013.data22_17]
noncomputable def data0_6 : Block := childBatch 20 0 2929 3987 [Edge20S013.data22_17, Edge20S013.data22_18, Edge20S013.data22_19]
noncomputable def data0_7 : Block := childBatch 20 0 896 3988 [Edge20S013.data22_19, Edge20S013.data22_20]

noncomputable def data1_0 : Block := childBatch 20 0 0 3593 [data0_0]
noncomputable def data1_1 : Block := childBatch 20 0 3593 3594 [data0_0, data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 20 0 228 3594 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 20 0 1223 3594 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 20 0 2353 3594 [data0_4, data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 20 0 541 3594 [data0_6, data0_7]

noncomputable def data2_0 : Block := childBatch 20 0 0 3199 [data1_0]
noncomputable def data2_1 : Block := childBatch 20 0 3199 3200 [data1_0, data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 20 0 632 3199 [data1_2, data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 20 0 323 3200 [data1_4, data1_5]

noncomputable def data3_0 : Block := childBatch 20 0 0 3153 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 20 0 1201 3154 [data2_1, data2_2, data2_3]

noncomputable def data4_0 : Block := childBatch 20 0 0 2137 [data3_0, data3_1]

noncomputable def data5_0 : Block := childBatch 20 0 0 311 [data4_0]

noncomputable def data6_0 : Block := childBatch 20 0 0 2 [data5_0]

