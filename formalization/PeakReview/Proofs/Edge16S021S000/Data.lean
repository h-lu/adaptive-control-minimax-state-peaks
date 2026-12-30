module

public import PeakReview.Proofs.Edge16S021.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S021S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3932 [Edge16S021.data26_0, Edge16S021.data26_1, Edge16S021.data26_2, Edge16S021.data26_3]
noncomputable def data0_1 : Block := childBatch 16 0 691 3933 [Edge16S021.data26_3, Edge16S021.data26_4, Edge16S021.data26_5]
noncomputable def data0_2 : Block := childBatch 16 0 1291 3933 [Edge16S021.data26_5, Edge16S021.data26_6, Edge16S021.data26_7]
noncomputable def data0_3 : Block := childBatch 16 0 768 3933 [Edge16S021.data26_7, Edge16S021.data26_8]
noncomputable def data0_4 : Block := childBatch 16 0 2201 3933 [Edge16S021.data26_8, Edge16S021.data26_9, Edge16S021.data26_10]
noncomputable def data0_5 : Block := childBatch 16 0 1518 3933 [Edge16S021.data26_10, Edge16S021.data26_11, Edge16S021.data26_12]
noncomputable def data0_6 : Block := childBatch 16 0 1493 3933 [Edge16S021.data26_12, Edge16S021.data26_13, Edge16S021.data26_14]
noncomputable def data0_7 : Block := childBatch 16 0 764 3933 [Edge16S021.data26_14, Edge16S021.data26_15]
noncomputable def data0_8 : Block := childBatch 16 0 2009 3933 [Edge16S021.data26_15, Edge16S021.data26_16, Edge16S021.data26_17]
noncomputable def data0_9 : Block := childBatch 16 0 310 3933 [Edge16S021.data26_17, Edge16S021.data26_18]

noncomputable def data1_0 : Block := childBatch 16 0 0 3411 [data0_0, data0_1, data0_2]
noncomputable def data1_1 : Block := childBatch 16 0 1468 3412 [data0_2, data0_3, data0_4]
noncomputable def data1_2 : Block := childBatch 16 0 1347 3412 [data0_4, data0_5, data0_6]
noncomputable def data1_3 : Block := childBatch 16 0 1739 3412 [data0_6, data0_7, data0_8]
noncomputable def data1_4 : Block := childBatch 16 0 855 3412 [data0_8, data0_9]

noncomputable def data2_0 : Block := childBatch 16 0 0 2834 [data1_0, data1_1, data1_2, data1_3]
noncomputable def data2_1 : Block := childBatch 16 0 334 2834 [data1_3, data1_4]

noncomputable def data3_0 : Block := childBatch 16 0 0 806 [data2_0, data2_1]

noncomputable def data4_0 : Block := childBatch 16 0 0 21 [data3_0]

