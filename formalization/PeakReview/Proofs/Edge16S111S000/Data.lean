module

public import PeakReview.Proofs.Edge16S111.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S111S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3920 [Edge16S111.data27_0, Edge16S111.data27_1]
noncomputable def data0_1 : Block := childBatch 16 0 966 3921 [Edge16S111.data27_1, Edge16S111.data27_2]
noncomputable def data0_2 : Block := childBatch 16 0 1977 3921 [Edge16S111.data27_2, Edge16S111.data27_3]
noncomputable def data0_3 : Block := childBatch 16 0 2772 3921 [Edge16S111.data27_3, Edge16S111.data27_4, Edge16S111.data27_5]
noncomputable def data0_4 : Block := childBatch 16 0 441 3921 [Edge16S111.data27_5, Edge16S111.data27_6]
noncomputable def data0_5 : Block := childBatch 16 0 1139 3921 [Edge16S111.data27_6, Edge16S111.data27_7]
noncomputable def data0_6 : Block := childBatch 16 0 1888 3920 [Edge16S111.data27_7, Edge16S111.data27_8]
noncomputable def data0_7 : Block := childBatch 16 0 2548 3921 [Edge16S111.data27_8, Edge16S111.data27_9, Edge16S111.data27_10]
noncomputable def data0_8 : Block := childBatch 16 0 487 3921 [Edge16S111.data27_10, Edge16S111.data27_11]
noncomputable def data0_9 : Block := childBatch 16 0 1741 3921 [Edge16S111.data27_11, Edge16S111.data27_12, Edge16S111.data27_13]
noncomputable def data0_10 : Block := childBatch 16 0 29 3921 [Edge16S111.data27_13, Edge16S111.data27_14]
noncomputable def data0_11 : Block := childBatch 16 0 1011 3921 [Edge16S111.data27_14, Edge16S111.data27_15]
noncomputable def data0_12 : Block := childBatch 16 0 1578 3921 [Edge16S111.data27_15, Edge16S111.data27_16]

noncomputable def data1_0 : Block := childBatch 16 0 0 3643 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1178 3643 [data0_1, data0_2, data0_3]
noncomputable def data1_2 : Block := childBatch 16 0 238 3643 [data0_3, data0_4]
noncomputable def data1_3 : Block := childBatch 16 0 1685 3643 [data0_4, data0_5, data0_6]
noncomputable def data1_4 : Block := childBatch 16 0 663 3643 [data0_6, data0_7]
noncomputable def data1_5 : Block := childBatch 16 0 1778 3643 [data0_7, data0_8, data0_9]
noncomputable def data1_6 : Block := childBatch 16 0 1096 3643 [data0_9, data0_10, data0_11]
noncomputable def data1_7 : Block := childBatch 16 0 745 3644 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 2797 [data1_0, data1_1, data1_2]
noncomputable def data2_1 : Block := childBatch 16 0 832 2798 [data1_2, data1_3, data1_4, data1_5]
noncomputable def data2_2 : Block := childBatch 16 0 382 2798 [data1_5, data1_6, data1_7]

noncomputable def data3_0 : Block := childBatch 16 0 0 1859 [data2_0, data2_1, data2_2]

noncomputable def data4_0 : Block := childBatch 16 0 0 260 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 66 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2 [data5_0]

