module

public import PeakReview.Proofs.Edge16S093.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S093S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 137 3762 [Edge16S093.data27_17, Edge16S093.data27_18]
noncomputable def data0_1 : Block := childBatch 16 0 908 3762 [Edge16S093.data27_18, Edge16S093.data27_19]
noncomputable def data0_2 : Block := childBatch 16 0 1608 3762 [Edge16S093.data27_19, Edge16S093.data27_20]
noncomputable def data0_3 : Block := childBatch 16 0 2361 3762 [Edge16S093.data27_20, Edge16S093.data27_21]
noncomputable def data0_4 : Block := childBatch 16 0 3031 3762 [Edge16S093.data27_21, Edge16S093.data27_22, Edge16S093.data27_23]
noncomputable def data0_5 : Block := childBatch 16 0 587 3762 [Edge16S093.data27_23, Edge16S093.data27_24]
noncomputable def data0_6 : Block := childBatch 16 0 1194 3762 [Edge16S093.data27_24, Edge16S093.data27_25]
noncomputable def data0_7 : Block := childBatch 16 0 1958 3762 [Edge16S093.data27_25, Edge16S093.data27_26]
noncomputable def data0_8 : Block := childBatch 16 0 2845 3762 [Edge16S093.data27_26, Edge16S093.data27_27, Edge16S093.data27_28]
noncomputable def data0_9 : Block := childBatch 16 0 639 3762 [Edge16S093.data27_28, Edge16S093.data27_29]
noncomputable def data0_10 : Block := childBatch 16 0 1406 3762 [Edge16S093.data27_29, Edge16S093.data27_30]
noncomputable def data0_11 : Block := childBatch 16 0 2125 3762 [Edge16S093.data27_30, Edge16S093.data27_31]
noncomputable def data0_12 : Block := childBatch 16 0 2930 3763 [Edge16S093.data27_31, Edge16S093.data27_32]

noncomputable def data1_0 : Block := childBatch 16 0 0 3697 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1340 3698 [data0_1, data0_2, data0_3]
noncomputable def data1_2 : Block := childBatch 16 0 187 3697 [data0_3, data0_4]
noncomputable def data1_3 : Block := childBatch 16 0 1408 3698 [data0_4, data0_5, data0_6]
noncomputable def data1_4 : Block := childBatch 16 0 130 3697 [data0_6, data0_7]
noncomputable def data1_5 : Block := childBatch 16 0 1664 3698 [data0_7, data0_8, data0_9]
noncomputable def data1_6 : Block := childBatch 16 0 920 3697 [data0_9, data0_10, data0_11]
noncomputable def data1_7 : Block := childBatch 16 0 154 3698 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3582 [data1_0, data1_1, data1_2]
noncomputable def data2_1 : Block := childBatch 16 0 66 3583 [data1_2, data1_3]
noncomputable def data2_2 : Block := childBatch 16 0 1690 3583 [data1_3, data1_4, data1_5]
noncomputable def data2_3 : Block := childBatch 16 0 1576 3583 [data1_5, data1_6, data1_7]

noncomputable def data3_0 : Block := childBatch 16 0 0 2598 [data2_0, data2_1, data2_2]
noncomputable def data3_1 : Block := childBatch 16 0 10 2599 [data2_2, data2_3]

noncomputable def data4_0 : Block := childBatch 16 0 0 1655 [data3_0, data3_1]

noncomputable def data5_0 : Block := childBatch 16 0 0 369 [data4_0]

