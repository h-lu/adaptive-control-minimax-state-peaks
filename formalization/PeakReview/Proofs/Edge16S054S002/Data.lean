module

public import PeakReview.Proofs.Edge16S054.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S054S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 771 3916 [Edge16S054.data27_22, Edge16S054.data27_23]
noncomputable def data0_1 : Block := childBatch 16 0 864 3917 [Edge16S054.data27_23, Edge16S054.data27_24]
noncomputable def data0_2 : Block := childBatch 16 0 1231 3916 [Edge16S054.data27_24, Edge16S054.data27_25]
noncomputable def data0_3 : Block := childBatch 16 0 1702 3917 [Edge16S054.data27_25, Edge16S054.data27_26]
noncomputable def data0_4 : Block := childBatch 16 0 2305 3916 [Edge16S054.data27_26, Edge16S054.data27_27]
noncomputable def data0_5 : Block := childBatch 16 0 3079 3917 [Edge16S054.data27_27, Edge16S054.data27_28, Edge16S054.data27_29]
noncomputable def data0_6 : Block := childBatch 16 0 734 3916 [Edge16S054.data27_29, Edge16S054.data27_30]
noncomputable def data0_7 : Block := childBatch 16 0 1544 3917 [Edge16S054.data27_30, Edge16S054.data27_31]
noncomputable def data0_8 : Block := childBatch 16 0 2270 3916 [Edge16S054.data27_31, Edge16S054.data27_32]
noncomputable def data0_9 : Block := childBatch 16 0 2722 3917 [Edge16S054.data27_32, Edge16S054.data27_33]
noncomputable def data0_10 : Block := childBatch 16 0 3094 3916 [Edge16S054.data27_33, Edge16S054.data27_34]
noncomputable def data0_11 : Block := childBatch 16 0 3263 3917 [Edge16S054.data27_34, Edge16S054.data27_35]

noncomputable def data1_0 : Block := childBatch 16 0 0 3721 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1450 3722 [data0_1, data0_2, data0_3]
noncomputable def data1_2 : Block := childBatch 16 0 1002 3722 [data0_3, data0_4, data0_5]
noncomputable def data1_3 : Block := childBatch 16 0 1300 3722 [data0_5, data0_6, data0_7]
noncomputable def data1_4 : Block := childBatch 16 0 1730 3722 [data0_7, data0_8, data0_9]
noncomputable def data1_5 : Block := childBatch 16 0 1810 3722 [data0_9, data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3443 [data1_0, data1_1, data1_2]
noncomputable def data2_1 : Block := childBatch 16 0 835 3444 [data1_2, data1_3, data1_4, data1_5]

noncomputable def data3_0 : Block := childBatch 16 0 0 1858 [data2_0, data2_1]

noncomputable def data4_0 : Block := childBatch 16 0 0 334 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 206 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 73 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 28 [data6_0]

