module

public import PeakReview.Proofs.Edge16S054.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S054S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1579 3916 [Edge16S054.data27_10, Edge16S054.data27_11]
noncomputable def data0_1 : Block := childBatch 16 0 923 3917 [Edge16S054.data27_11, Edge16S054.data27_12]
noncomputable def data0_2 : Block := childBatch 16 0 402 3916 [Edge16S054.data27_12]
noncomputable def data0_3 : Block := childBatch 16 0 4318 3917 [Edge16S054.data27_12, Edge16S054.data27_13]
noncomputable def data0_4 : Block := childBatch 16 0 3865 3916 [Edge16S054.data27_13, Edge16S054.data27_14]
noncomputable def data0_5 : Block := childBatch 16 0 3390 3917 [Edge16S054.data27_14, Edge16S054.data27_15]
noncomputable def data0_6 : Block := childBatch 16 0 3023 3916 [Edge16S054.data27_15, Edge16S054.data27_16]
noncomputable def data0_7 : Block := childBatch 16 0 2756 3917 [Edge16S054.data27_16, Edge16S054.data27_17]
noncomputable def data0_8 : Block := childBatch 16 0 3076 3916 [Edge16S054.data27_17, Edge16S054.data27_18, Edge16S054.data27_19]
noncomputable def data0_9 : Block := childBatch 16 0 239 3917 [Edge16S054.data27_19, Edge16S054.data27_20]
noncomputable def data0_10 : Block := childBatch 16 0 461 3916 [Edge16S054.data27_20, Edge16S054.data27_21]
noncomputable def data0_11 : Block := childBatch 16 0 696 3917 [Edge16S054.data27_21, Edge16S054.data27_22]

noncomputable def data1_0 : Block := childBatch 16 0 0 3629 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3629 3630 [data0_0, data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 29 3629 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 89 3630 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 238 3629 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 451 3630 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 789 3629 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 1419 3630 [data0_7, data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 16 0 78 3629 [data0_9, data0_10]
noncomputable def data1_9 : Block := childBatch 16 0 1203 3630 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3874 [data1_0, data1_1, data1_2]
noncomputable def data2_1 : Block := childBatch 16 0 658 3874 [data1_2, data1_3, data1_4]
noncomputable def data2_2 : Block := childBatch 16 0 1209 3874 [data1_4, data1_5, data1_6, data1_7]
noncomputable def data2_3 : Block := childBatch 16 0 101 3875 [data1_7, data1_8, data1_9]

noncomputable def data3_0 : Block := childBatch 16 0 0 2587 [data2_0, data2_1, data2_2, data2_3]

noncomputable def data4_0 : Block := childBatch 16 0 0 94 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 13 [data4_0]

