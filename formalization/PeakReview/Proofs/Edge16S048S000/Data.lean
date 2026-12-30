module

public import PeakReview.Proofs.Edge16S048.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3755 [Edge16S048.data28_0]
noncomputable def data0_1 : Block := childBatch 16 0 3755 3756 [Edge16S048.data28_0, Edge16S048.data28_1]
noncomputable def data0_2 : Block := childBatch 16 0 3471 3756 [Edge16S048.data28_1, Edge16S048.data28_2]
noncomputable def data0_3 : Block := childBatch 16 0 3233 3755 [Edge16S048.data28_2, Edge16S048.data28_3]
noncomputable def data0_4 : Block := childBatch 16 0 3093 3756 [Edge16S048.data28_3, Edge16S048.data28_4]
noncomputable def data0_5 : Block := childBatch 16 0 3051 3756 [Edge16S048.data28_4, Edge16S048.data28_5]
noncomputable def data0_6 : Block := childBatch 16 0 2890 3755 [Edge16S048.data28_5, Edge16S048.data28_6]
noncomputable def data0_7 : Block := childBatch 16 0 2716 3756 [Edge16S048.data28_6, Edge16S048.data28_7]
noncomputable def data0_8 : Block := childBatch 16 0 2473 3756 [Edge16S048.data28_7, Edge16S048.data28_8]
noncomputable def data0_9 : Block := childBatch 16 0 2200 3755 [Edge16S048.data28_8, Edge16S048.data28_9]
noncomputable def data0_10 : Block := childBatch 16 0 1905 3756 [Edge16S048.data28_9, Edge16S048.data28_10]
noncomputable def data0_11 : Block := childBatch 16 0 1633 3756 [Edge16S048.data28_10, Edge16S048.data28_11]

noncomputable def data1_0 : Block := childBatch 16 0 0 3911 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1691 3911 [data0_1, data0_2, data0_3]
noncomputable def data1_2 : Block := childBatch 16 0 1165 3911 [data0_3, data0_4, data0_5]
noncomputable def data1_3 : Block := childBatch 16 0 606 3912 [data0_5, data0_6]
noncomputable def data1_4 : Block := childBatch 16 0 2210 3911 [data0_6, data0_7, data0_8]
noncomputable def data1_5 : Block := childBatch 16 0 1480 3911 [data0_8, data0_9, data0_10]
noncomputable def data1_6 : Block := childBatch 16 0 717 3912 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3563 [data1_0, data1_1, data1_2]
noncomputable def data2_1 : Block := childBatch 16 0 933 3564 [data1_2, data1_3, data1_4]
noncomputable def data2_2 : Block := childBatch 16 0 1241 3564 [data1_4, data1_5, data1_6]

noncomputable def data3_0 : Block := childBatch 16 0 0 2855 [data2_0, data2_1, data2_2]

noncomputable def data4_0 : Block := childBatch 16 0 0 432 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 33 [data4_0]

