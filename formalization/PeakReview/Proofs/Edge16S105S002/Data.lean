module

public import PeakReview.Proofs.Edge16S105.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 120 3848 [Edge16S105.data27_26, Edge16S105.data27_27]
noncomputable def data0_1 : Block := childBatch 16 0 754 3848 [Edge16S105.data27_27, Edge16S105.data27_28]
noncomputable def data0_2 : Block := childBatch 16 0 1590 3849 [Edge16S105.data27_28, Edge16S105.data27_29]
noncomputable def data0_3 : Block := childBatch 16 0 2473 3848 [Edge16S105.data27_29, Edge16S105.data27_30, Edge16S105.data27_31]
noncomputable def data0_4 : Block := childBatch 16 0 675 3848 [Edge16S105.data27_31, Edge16S105.data27_32]
noncomputable def data0_5 : Block := childBatch 16 0 1435 3849 [Edge16S105.data27_32, Edge16S105.data27_33]
noncomputable def data0_6 : Block := childBatch 16 0 2180 3848 [Edge16S105.data27_33, Edge16S105.data27_34]
noncomputable def data0_7 : Block := childBatch 16 0 2717 3848 [Edge16S105.data27_34, Edge16S105.data27_35, Edge16S105.data27_36]
noncomputable def data0_8 : Block := childBatch 16 0 585 3849 [Edge16S105.data27_36, Edge16S105.data27_37]
noncomputable def data0_9 : Block := childBatch 16 0 1326 3848 [Edge16S105.data27_37, Edge16S105.data27_38]
noncomputable def data0_10 : Block := childBatch 16 0 1994 3849 [Edge16S105.data27_38, Edge16S105.data27_39]

noncomputable def data1_0 : Block := childBatch 16 0 0 3524 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1176 3525 [data0_1, data0_2, data0_3]
noncomputable def data1_2 : Block := childBatch 16 0 803 3525 [data0_3, data0_4, data0_5]
noncomputable def data1_3 : Block := childBatch 16 0 485 3524 [data0_5, data0_6, data0_7]
noncomputable def data1_4 : Block := childBatch 16 0 208 3525 [data0_7, data0_8, data0_9]
noncomputable def data1_5 : Block := childBatch 16 0 13 3525 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3930 [data1_0, data1_1, data1_2, data1_3]
noncomputable def data2_1 : Block := childBatch 16 0 981 3931 [data1_3, data1_4, data1_5]

noncomputable def data3_0 : Block := childBatch 16 0 0 1724 [data2_0, data2_1]

noncomputable def data4_0 : Block := childBatch 16 0 0 196 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 11 [data4_0]

