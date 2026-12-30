module

public import PeakReview.Proofs.Edge16S105.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 973 3848 [Edge16S105.data27_13, Edge16S105.data27_14]
noncomputable def data0_1 : Block := childBatch 16 0 1382 3848 [Edge16S105.data27_14, Edge16S105.data27_15]
noncomputable def data0_2 : Block := childBatch 16 0 1875 3848 [Edge16S105.data27_15, Edge16S105.data27_16]
noncomputable def data0_3 : Block := childBatch 16 0 2257 3849 [Edge16S105.data27_16, Edge16S105.data27_17]
noncomputable def data0_4 : Block := childBatch 16 0 2866 3848 [Edge16S105.data27_17, Edge16S105.data27_18, Edge16S105.data27_19]
noncomputable def data0_5 : Block := childBatch 16 0 80 3848 [Edge16S105.data27_19, Edge16S105.data27_20]
noncomputable def data0_6 : Block := childBatch 16 0 476 3848 [Edge16S105.data27_20, Edge16S105.data27_21]
noncomputable def data0_7 : Block := childBatch 16 0 832 3849 [Edge16S105.data27_21, Edge16S105.data27_22]
noncomputable def data0_8 : Block := childBatch 16 0 1362 3848 [Edge16S105.data27_22, Edge16S105.data27_23]
noncomputable def data0_9 : Block := childBatch 16 0 2027 3848 [Edge16S105.data27_23, Edge16S105.data27_24]
noncomputable def data0_10 : Block := childBatch 16 0 2822 3849 [Edge16S105.data27_24, Edge16S105.data27_25, Edge16S105.data27_26]

noncomputable def data1_0 : Block := childBatch 16 0 0 3544 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 954 3544 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1935 3545 [data0_2, data0_3, data0_4]
noncomputable def data1_3 : Block := childBatch 16 0 266 3544 [data0_4, data0_5]
noncomputable def data1_4 : Block := childBatch 16 0 1217 3544 [data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 16 0 2035 3545 [data0_6, data0_7, data0_8]
noncomputable def data1_6 : Block := childBatch 16 0 261 3544 [data0_8, data0_9]
noncomputable def data1_7 : Block := childBatch 16 0 1403 3545 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3466 [data1_0, data1_1, data1_2]
noncomputable def data2_1 : Block := childBatch 16 0 479 3466 [data1_2, data1_3, data1_4, data1_5]
noncomputable def data2_2 : Block := childBatch 16 0 47 3467 [data1_5, data1_6, data1_7]

noncomputable def data3_0 : Block := childBatch 16 0 0 2793 [data2_0, data2_1, data2_2]

noncomputable def data4_0 : Block := childBatch 16 0 0 519 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 58 [data4_0]

