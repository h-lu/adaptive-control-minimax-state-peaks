module

public import PeakReview.Proofs.Edge16S048.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2772 3755 [Edge16S048.data28_22, Edge16S048.data28_23]
noncomputable def data0_1 : Block := childBatch 16 0 2374 3756 [Edge16S048.data28_23, Edge16S048.data28_24]
noncomputable def data0_2 : Block := childBatch 16 0 1987 3756 [Edge16S048.data28_24, Edge16S048.data28_25]
noncomputable def data0_3 : Block := childBatch 16 0 1675 3756 [Edge16S048.data28_25, Edge16S048.data28_26]
noncomputable def data0_4 : Block := childBatch 16 0 1358 3755 [Edge16S048.data28_26, Edge16S048.data28_27]
noncomputable def data0_5 : Block := childBatch 16 0 1147 3756 [Edge16S048.data28_27, Edge16S048.data28_28]
noncomputable def data0_6 : Block := childBatch 16 0 753 3756 [Edge16S048.data28_28, Edge16S048.data28_29]
noncomputable def data0_7 : Block := childBatch 16 0 472 3756 [Edge16S048.data28_29, Edge16S048.data28_30]
noncomputable def data0_8 : Block := childBatch 16 0 214 3755 [Edge16S048.data28_30, Edge16S048.data28_31]
noncomputable def data0_9 : Block := childBatch 16 0 120 3756 [Edge16S048.data28_31, Edge16S048.data28_32]
noncomputable def data0_10 : Block := childBatch 16 0 514 3756 [Edge16S048.data28_32, Edge16S048.data28_33, Edge16S048.data28_34]
noncomputable def data0_11 : Block := childBatch 16 0 1038 3756 [Edge16S048.data28_34, Edge16S048.data28_35, Edge16S048.data28_36, Edge16S048.data28_37, Edge16S048.data28_38]

noncomputable def data1_0 : Block := childBatch 16 0 0 3938 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1436 3939 [data0_1, data0_2, data0_3]
noncomputable def data1_2 : Block := childBatch 16 0 268 3939 [data0_3, data0_4]
noncomputable def data1_3 : Block := childBatch 16 0 1643 3939 [data0_4, data0_5, data0_6]
noncomputable def data1_4 : Block := childBatch 16 0 472 3939 [data0_6, data0_7]
noncomputable def data1_5 : Block := childBatch 16 0 1995 3939 [data0_7, data0_8, data0_9]
noncomputable def data1_6 : Block := childBatch 16 0 833 3939 [data0_9, data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3164 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1222 3165 [data1_1, data1_2, data1_3]
noncomputable def data2_2 : Block := childBatch 16 0 198 3164 [data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 16 0 1430 3165 [data1_4, data1_5, data1_6]

noncomputable def data3_0 : Block := childBatch 16 0 0 3652 [data2_0, data2_1, data2_2, data2_3]

noncomputable def data4_0 : Block := childBatch 16 0 0 801 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 79 [data4_0]

