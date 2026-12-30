module

public import PeakReview.Proofs.Edge16S018.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S018S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1858 3792 [Edge16S018.data25_16, Edge16S018.data25_17]
noncomputable def data0_1 : Block := childBatch 16 0 2813 3793 [Edge16S018.data25_17, Edge16S018.data25_18, Edge16S018.data25_19]
noncomputable def data0_2 : Block := childBatch 16 0 680 3793 [Edge16S018.data25_19, Edge16S018.data25_20]
noncomputable def data0_3 : Block := childBatch 16 0 1795 3793 [Edge16S018.data25_20, Edge16S018.data25_21, Edge16S018.data25_22]
noncomputable def data0_4 : Block := childBatch 16 0 36 3793 [Edge16S018.data25_22, Edge16S018.data25_23]
noncomputable def data0_5 : Block := childBatch 16 0 584 3792 [Edge16S018.data25_23, Edge16S018.data25_24]
noncomputable def data0_6 : Block := childBatch 16 0 1099 3793 [Edge16S018.data25_24, Edge16S018.data25_25]
noncomputable def data0_7 : Block := childBatch 16 0 1432 3793 [Edge16S018.data25_25, Edge16S018.data25_26]
noncomputable def data0_8 : Block := childBatch 16 0 2021 3793 [Edge16S018.data25_26, Edge16S018.data25_27]
noncomputable def data0_9 : Block := childBatch 16 0 2625 3793 [Edge16S018.data25_27, Edge16S018.data25_28]
noncomputable def data0_10 : Block := childBatch 16 0 3214 3793 [Edge16S018.data25_28, Edge16S018.data25_29, Edge16S018.data25_30]

noncomputable def data1_0 : Block := childBatch 16 0 0 3579 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1353 3579 [data0_1, data0_2, data0_3]
noncomputable def data1_2 : Block := childBatch 16 0 733 3580 [data0_3, data0_4]
noncomputable def data1_3 : Block := childBatch 16 0 2236 3579 [data0_4, data0_5, data0_6]
noncomputable def data1_4 : Block := childBatch 16 0 1000 3580 [data0_6, data0_7]
noncomputable def data1_5 : Block := childBatch 16 0 2246 3579 [data0_7, data0_8, data0_9]
noncomputable def data1_6 : Block := childBatch 16 0 1223 3580 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3095 [data1_0, data1_1, data1_2, data1_3, data1_4]
noncomputable def data2_1 : Block := childBatch 16 0 485 3095 [data1_4, data1_5, data1_6]

noncomputable def data3_0 : Block := childBatch 16 0 0 855 [data2_0, data2_1]

noncomputable def data4_0 : Block := childBatch 16 0 0 98 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 6 [data4_0]

