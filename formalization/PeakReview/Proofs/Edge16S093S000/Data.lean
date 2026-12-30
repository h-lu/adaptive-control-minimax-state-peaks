module

public import PeakReview.Proofs.Edge16S093.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S093S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3762 [Edge16S093.data27_0, Edge16S093.data27_1]
noncomputable def data0_1 : Block := childBatch 16 0 1547 3762 [Edge16S093.data27_1, Edge16S093.data27_2]
noncomputable def data0_2 : Block := childBatch 16 0 2483 3762 [Edge16S093.data27_2, Edge16S093.data27_3]
noncomputable def data0_3 : Block := childBatch 16 0 2903 3762 [Edge16S093.data27_3, Edge16S093.data27_4, Edge16S093.data27_5]
noncomputable def data0_4 : Block := childBatch 16 0 757 3762 [Edge16S093.data27_5, Edge16S093.data27_6]
noncomputable def data0_5 : Block := childBatch 16 0 2234 3762 [Edge16S093.data27_6, Edge16S093.data27_7, Edge16S093.data27_8]
noncomputable def data0_6 : Block := childBatch 16 0 148 3762 [Edge16S093.data27_8, Edge16S093.data27_9]
noncomputable def data0_7 : Block := childBatch 16 0 1323 3762 [Edge16S093.data27_9, Edge16S093.data27_10]
noncomputable def data0_8 : Block := childBatch 16 0 2533 3762 [Edge16S093.data27_10, Edge16S093.data27_11, Edge16S093.data27_12]
noncomputable def data0_9 : Block := childBatch 16 0 523 3762 [Edge16S093.data27_12, Edge16S093.data27_13]
noncomputable def data0_10 : Block := childBatch 16 0 1348 3762 [Edge16S093.data27_13, Edge16S093.data27_14]
noncomputable def data0_11 : Block := childBatch 16 0 2001 3762 [Edge16S093.data27_14, Edge16S093.data27_15]
noncomputable def data0_12 : Block := childBatch 16 0 2538 3763 [Edge16S093.data27_15, Edge16S093.data27_16, Edge16S093.data27_17]

noncomputable def data1_0 : Block := childBatch 16 0 0 3553 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 2254 3554 [data0_1, data0_2, data0_3]
noncomputable def data1_2 : Block := childBatch 16 0 894 3553 [data0_3, data0_4, data0_5]
noncomputable def data1_3 : Block := childBatch 16 0 518 3554 [data0_5, data0_6]
noncomputable def data1_4 : Block := childBatch 16 0 1810 3554 [data0_6, data0_7, data0_8]
noncomputable def data1_5 : Block := childBatch 16 0 1251 3553 [data0_8, data0_9, data0_10]
noncomputable def data1_6 : Block := childBatch 16 0 134 3554 [data0_10, data0_11]
noncomputable def data1_7 : Block := childBatch 16 0 1235 3554 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3705 [data1_0, data1_1, data1_2, data1_3]
noncomputable def data2_1 : Block := childBatch 16 0 234 3705 [data1_3, data1_4, data1_5]
noncomputable def data2_2 : Block := childBatch 16 0 1197 3705 [data1_5, data1_6, data1_7]

noncomputable def data3_0 : Block := childBatch 16 0 0 3291 [data2_0, data2_1, data2_2]

noncomputable def data4_0 : Block := childBatch 16 0 0 890 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 159 [data4_0]

