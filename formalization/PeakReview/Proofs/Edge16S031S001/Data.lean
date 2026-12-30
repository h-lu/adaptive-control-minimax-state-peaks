module

public import PeakReview.Proofs.Edge16S031.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2924 3787 [Edge16S031.data25_11, Edge16S031.data25_12]
noncomputable def data0_1 : Block := childBatch 16 0 2937 3787 [Edge16S031.data25_12, Edge16S031.data25_13]
noncomputable def data0_2 : Block := childBatch 16 0 3168 3787 [Edge16S031.data25_13, Edge16S031.data25_14]
noncomputable def data0_3 : Block := childBatch 16 0 3178 3787 [Edge16S031.data25_14, Edge16S031.data25_15]
noncomputable def data0_4 : Block := childBatch 16 0 3281 3787 [Edge16S031.data25_15, Edge16S031.data25_16]
noncomputable def data0_5 : Block := childBatch 16 0 3373 3787 [Edge16S031.data25_16, Edge16S031.data25_17]
noncomputable def data0_6 : Block := childBatch 16 0 3503 3787 [Edge16S031.data25_17, Edge16S031.data25_18]
noncomputable def data0_7 : Block := childBatch 16 0 3344 3787 [Edge16S031.data25_18, Edge16S031.data25_19]
noncomputable def data0_8 : Block := childBatch 16 0 3383 3787 [Edge16S031.data25_19, Edge16S031.data25_20, Edge16S031.data25_21]
noncomputable def data0_9 : Block := childBatch 16 0 113 3787 [Edge16S031.data25_21, Edge16S031.data25_22]
noncomputable def data0_10 : Block := childBatch 16 0 102 3787 [Edge16S031.data25_22]

noncomputable def data1_0 : Block := childBatch 16 0 0 3953 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 389 3954 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 876 3953 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1408 3954 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 2129 3953 [data0_4, data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 16 0 1046 3954 [data0_6, data0_7, data0_8]
noncomputable def data1_6 : Block := childBatch 16 0 42 3953 [data0_8, data0_9]
noncomputable def data1_7 : Block := childBatch 16 0 1330 3954 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3568 [data1_0, data1_1, data1_2]
noncomputable def data2_1 : Block := childBatch 16 0 92 3569 [data1_2, data1_3, data1_4]
noncomputable def data2_2 : Block := childBatch 16 0 361 3569 [data1_4, data1_5, data1_6, data1_7]

noncomputable def data3_0 : Block := childBatch 16 0 0 1152 [data2_0, data2_1, data2_2]

noncomputable def data4_0 : Block := childBatch 16 0 0 63 [data3_0]

