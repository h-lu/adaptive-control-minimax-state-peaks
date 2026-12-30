module

public import PeakReview.Proofs.Edge16S048.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1292 3755 [Edge16S048.data28_11, Edge16S048.data28_12]
noncomputable def data0_1 : Block := childBatch 16 0 1071 3756 [Edge16S048.data28_12, Edge16S048.data28_13]
noncomputable def data0_2 : Block := childBatch 16 0 826 3756 [Edge16S048.data28_13, Edge16S048.data28_14]
noncomputable def data0_3 : Block := childBatch 16 0 644 3755 [Edge16S048.data28_14, Edge16S048.data28_15]
noncomputable def data0_4 : Block := childBatch 16 0 535 3756 [Edge16S048.data28_15, Edge16S048.data28_16]
noncomputable def data0_5 : Block := childBatch 16 0 435 3756 [Edge16S048.data28_16, Edge16S048.data28_17]
noncomputable def data0_6 : Block := childBatch 16 0 312 3755 [Edge16S048.data28_17, Edge16S048.data28_18]
noncomputable def data0_7 : Block := childBatch 16 0 155 3756 [Edge16S048.data28_18]
noncomputable def data0_8 : Block := childBatch 16 0 3911 3756 [Edge16S048.data28_18, Edge16S048.data28_19]
noncomputable def data0_9 : Block := childBatch 16 0 3718 3755 [Edge16S048.data28_19, Edge16S048.data28_20]
noncomputable def data0_10 : Block := childBatch 16 0 3496 3756 [Edge16S048.data28_20, Edge16S048.data28_21]
noncomputable def data0_11 : Block := childBatch 16 0 3178 3756 [Edge16S048.data28_21, Edge16S048.data28_22]

noncomputable def data1_0 : Block := childBatch 16 0 0 3549 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1245 3549 [data0_1, data0_2, data0_3]
noncomputable def data1_2 : Block := childBatch 16 0 250 3549 [data0_3, data0_4]
noncomputable def data1_3 : Block := childBatch 16 0 1569 3549 [data0_4, data0_5, data0_6]
noncomputable def data1_4 : Block := childBatch 16 0 507 3549 [data0_6, data0_7]
noncomputable def data1_5 : Block := childBatch 16 0 1717 3549 [data0_7, data0_8, data0_9]
noncomputable def data1_6 : Block := childBatch 16 0 444 3549 [data0_9, data0_10]
noncomputable def data1_7 : Block := childBatch 16 0 1524 3550 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3659 [data1_0, data1_1, data1_2]
noncomputable def data2_1 : Block := childBatch 16 0 1057 3659 [data1_2, data1_3, data1_4, data1_5]
noncomputable def data2_2 : Block := childBatch 16 0 1097 3660 [data1_5, data1_6, data1_7]

noncomputable def data3_0 : Block := childBatch 16 0 0 2760 [data2_0, data2_1, data2_2]

noncomputable def data4_0 : Block := childBatch 16 0 0 596 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 58 [data4_0]

