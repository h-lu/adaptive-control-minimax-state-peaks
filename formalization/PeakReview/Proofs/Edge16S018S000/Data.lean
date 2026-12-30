module

public import PeakReview.Proofs.Edge16S018.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S018S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3792 [Edge16S018.data25_0, Edge16S018.data25_1]
noncomputable def data0_1 : Block := childBatch 16 0 1943 3793 [Edge16S018.data25_1, Edge16S018.data25_2, Edge16S018.data25_3]
noncomputable def data0_2 : Block := childBatch 16 0 886 3793 [Edge16S018.data25_3, Edge16S018.data25_4]
noncomputable def data0_3 : Block := childBatch 16 0 2028 3793 [Edge16S018.data25_4, Edge16S018.data25_5, Edge16S018.data25_6]
noncomputable def data0_4 : Block := childBatch 16 0 672 3793 [Edge16S018.data25_6, Edge16S018.data25_7]
noncomputable def data0_5 : Block := childBatch 16 0 2003 3792 [Edge16S018.data25_7, Edge16S018.data25_8, Edge16S018.data25_9]
noncomputable def data0_6 : Block := childBatch 16 0 1047 3793 [Edge16S018.data25_9, Edge16S018.data25_10]
noncomputable def data0_7 : Block := childBatch 16 0 2333 3793 [Edge16S018.data25_10, Edge16S018.data25_11, Edge16S018.data25_12]
noncomputable def data0_8 : Block := childBatch 16 0 594 3793 [Edge16S018.data25_12, Edge16S018.data25_13]
noncomputable def data0_9 : Block := childBatch 16 0 1636 3793 [Edge16S018.data25_13, Edge16S018.data25_14, Edge16S018.data25_15]
noncomputable def data0_10 : Block := childBatch 16 0 648 3793 [Edge16S018.data25_15, Edge16S018.data25_16]

noncomputable def data1_0 : Block := childBatch 16 0 0 3622 [data0_0, data0_1, data0_2]
noncomputable def data1_1 : Block := childBatch 16 0 1053 3623 [data0_2, data0_3, data0_4, data0_5]
noncomputable def data1_2 : Block := childBatch 16 0 155 3622 [data0_5, data0_6, data0_7]
noncomputable def data1_3 : Block := childBatch 16 0 296 3623 [data0_7, data0_8, data0_9]
noncomputable def data1_4 : Block := childBatch 16 0 208 3623 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 2788 [data1_0, data1_1, data1_2, data1_3, data1_4]

noncomputable def data3_0 : Block := childBatch 16 0 0 69 [data2_0]

