module

public import PeakReview.Proofs.Edge16S092.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3918 [Edge16S092.data25_0, Edge16S092.data25_1]
noncomputable def data0_1 : Block := childBatch 16 0 1435 3918 [Edge16S092.data25_1, Edge16S092.data25_2]
noncomputable def data0_2 : Block := childBatch 16 0 2439 3919 [Edge16S092.data25_2, Edge16S092.data25_3, Edge16S092.data25_4]
noncomputable def data0_3 : Block := childBatch 16 0 297 3918 [Edge16S092.data25_4, Edge16S092.data25_5]
noncomputable def data0_4 : Block := childBatch 16 0 1320 3919 [Edge16S092.data25_5, Edge16S092.data25_6, Edge16S092.data25_7]
noncomputable def data0_5 : Block := childBatch 16 0 89 3918 [Edge16S092.data25_7, Edge16S092.data25_8]
noncomputable def data0_6 : Block := childBatch 16 0 1402 3919 [Edge16S092.data25_8, Edge16S092.data25_9]
noncomputable def data0_7 : Block := childBatch 16 0 2407 3918 [Edge16S092.data25_9, Edge16S092.data25_10, Edge16S092.data25_11]
noncomputable def data0_8 : Block := childBatch 16 0 680 3919 [Edge16S092.data25_11, Edge16S092.data25_12]
noncomputable def data0_9 : Block := childBatch 16 0 1324 3918 [Edge16S092.data25_12, Edge16S092.data25_13]
noncomputable def data0_10 : Block := childBatch 16 0 2281 3919 [Edge16S092.data25_13, Edge16S092.data25_14]

noncomputable def data1_0 : Block := childBatch 16 0 0 3517 [data0_0, data0_1, data0_2]
noncomputable def data1_1 : Block := childBatch 16 0 1119 3518 [data0_2, data0_3, data0_4]
noncomputable def data1_2 : Block := childBatch 16 0 1094 3518 [data0_4, data0_5, data0_6]
noncomputable def data1_3 : Block := childBatch 16 0 1040 3517 [data0_6, data0_7, data0_8]
noncomputable def data1_4 : Block := childBatch 16 0 284 3518 [data0_8, data0_9]
noncomputable def data1_5 : Block := childBatch 16 0 1331 3518 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3088 [data1_0, data1_1, data1_2]
noncomputable def data2_1 : Block := childBatch 16 0 499 3089 [data1_2, data1_3, data1_4]
noncomputable def data2_2 : Block := childBatch 16 0 854 3089 [data1_4, data1_5]

noncomputable def data3_0 : Block := childBatch 16 0 0 2770 [data2_0, data2_1, data2_2]

noncomputable def data4_0 : Block := childBatch 16 0 0 571 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 84 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 9 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 2 [data6_0]

