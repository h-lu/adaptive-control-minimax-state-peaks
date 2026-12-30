module

public import PeakReview.Proofs.Edge16S080.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3929 [Edge16S080.data24_0, Edge16S080.data24_1]
noncomputable def data0_1 : Block := childBatch 16 0 764 3929 [Edge16S080.data24_1, Edge16S080.data24_2]
noncomputable def data0_2 : Block := childBatch 16 0 1012 3930 [Edge16S080.data24_2, Edge16S080.data24_3]
noncomputable def data0_3 : Block := childBatch 16 0 1313 3929 [Edge16S080.data24_3, Edge16S080.data24_4]
noncomputable def data0_4 : Block := childBatch 16 0 1505 3930 [Edge16S080.data24_4, Edge16S080.data24_5]
noncomputable def data0_5 : Block := childBatch 16 0 1589 3929 [Edge16S080.data24_5, Edge16S080.data24_6]
noncomputable def data0_6 : Block := childBatch 16 0 1598 3930 [Edge16S080.data24_6, Edge16S080.data24_7]
noncomputable def data0_7 : Block := childBatch 16 0 1318 3929 [Edge16S080.data24_7, Edge16S080.data24_8]
noncomputable def data0_8 : Block := childBatch 16 0 793 3930 [Edge16S080.data24_8, Edge16S080.data24_9]
noncomputable def data0_9 : Block := childBatch 16 0 357 3929 [Edge16S080.data24_9]
noncomputable def data0_10 : Block := childBatch 16 0 4286 3930 [Edge16S080.data24_9, Edge16S080.data24_10]

noncomputable def data1_0 : Block := childBatch 16 0 0 4008 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1349 4009 [data0_1, data0_2, data0_3]
noncomputable def data1_2 : Block := childBatch 16 0 736 4008 [data0_3, data0_4, data0_5]
noncomputable def data1_3 : Block := childBatch 16 0 14 4009 [data0_5, data0_6]
noncomputable def data1_4 : Block := childBatch 16 0 1256 4008 [data0_6, data0_7]
noncomputable def data1_5 : Block := childBatch 16 0 2246 4009 [data0_7, data0_8]
noncomputable def data1_6 : Block := childBatch 16 0 2930 4008 [data0_8, data0_9]
noncomputable def data1_7 : Block := childBatch 16 0 3348 4009 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3524 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1674 3524 [data1_1, data1_2, data1_3]
noncomputable def data2_2 : Block := childBatch 16 0 1679 3525 [data1_3, data1_4, data1_5]
noncomputable def data2_3 : Block := childBatch 16 0 714 3524 [data1_5, data1_6]
noncomputable def data2_4 : Block := childBatch 16 0 1705 3525 [data1_6, data1_7]

noncomputable def data3_0 : Block := childBatch 16 0 0 3877 [data2_0, data2_1, data2_2, data2_3, data2_4]

noncomputable def data4_0 : Block := childBatch 16 0 0 138 [data3_0]

