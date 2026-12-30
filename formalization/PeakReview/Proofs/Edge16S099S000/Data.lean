module

public import PeakReview.Proofs.Edge16S099.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S099S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3863 [Edge16S099.data29_0, Edge16S099.data29_1]
noncomputable def data0_1 : Block := childBatch 16 0 2033 3863 [Edge16S099.data29_1, Edge16S099.data29_2, Edge16S099.data29_3]
noncomputable def data0_2 : Block := childBatch 16 0 1481 3863 [Edge16S099.data29_3, Edge16S099.data29_4, Edge16S099.data29_5]
noncomputable def data0_3 : Block := childBatch 16 0 796 3864 [Edge16S099.data29_5, Edge16S099.data29_6, Edge16S099.data29_7]
noncomputable def data0_4 : Block := childBatch 16 0 478 3863 [Edge16S099.data29_7, Edge16S099.data29_8, Edge16S099.data29_9]
noncomputable def data0_5 : Block := childBatch 16 0 403 3863 [Edge16S099.data29_9, Edge16S099.data29_10, Edge16S099.data29_11]
noncomputable def data0_6 : Block := childBatch 16 0 182 3864 [Edge16S099.data29_11, Edge16S099.data29_12]

noncomputable def data1_0 : Block := childBatch 16 0 0 3499 [data0_0, data0_1, data0_2]
noncomputable def data1_1 : Block := childBatch 16 0 423 3500 [data0_2, data0_3, data0_4]
noncomputable def data1_2 : Block := childBatch 16 0 783 3500 [data0_4, data0_5, data0_6]

noncomputable def data2_0 : Block := childBatch 16 0 0 3830 [data1_0, data1_1, data1_2]

noncomputable def data3_0 : Block := childBatch 16 0 0 1734 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 772 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 10 [data4_0]

