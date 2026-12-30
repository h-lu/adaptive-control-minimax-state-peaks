module

public import PeakReview.Proofs.Edge16S099.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S099S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1564 3863 [Edge16S099.data29_12, Edge16S099.data29_13, Edge16S099.data29_14]
noncomputable def data0_1 : Block := childBatch 16 0 351 3863 [Edge16S099.data29_14, Edge16S099.data29_15]
noncomputable def data0_2 : Block := childBatch 16 0 1936 3863 [Edge16S099.data29_15, Edge16S099.data29_16, Edge16S099.data29_17]
noncomputable def data0_3 : Block := childBatch 16 0 1582 3864 [Edge16S099.data29_17, Edge16S099.data29_18, Edge16S099.data29_19]
noncomputable def data0_4 : Block := childBatch 16 0 887 3863 [Edge16S099.data29_19, Edge16S099.data29_20, Edge16S099.data29_21]
noncomputable def data0_5 : Block := childBatch 16 0 94 3863 [Edge16S099.data29_21, Edge16S099.data29_22]
noncomputable def data0_6 : Block := childBatch 16 0 1461 3864 [Edge16S099.data29_22, Edge16S099.data29_23]

noncomputable def data1_0 : Block := childBatch 16 0 0 3416 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1347 3416 [data0_1, data0_2, data0_3]
noncomputable def data1_2 : Block := childBatch 16 0 687 3416 [data0_3, data0_4, data0_5]
noncomputable def data1_3 : Block := childBatch 16 0 311 3417 [data0_5, data0_6]

noncomputable def data2_0 : Block := childBatch 16 0 0 2870 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1536 2870 [data1_1, data1_2, data1_3]

noncomputable def data3_0 : Block := childBatch 16 0 0 2413 [data2_0, data2_1]

noncomputable def data4_0 : Block := childBatch 16 0 0 981 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 420 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 52 [data5_0]

