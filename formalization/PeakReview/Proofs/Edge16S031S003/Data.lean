module

public import PeakReview.Proofs.Edge16S031.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1409 3787 [Edge16S031.data25_33, Edge16S031.data25_34]
noncomputable def data0_1 : Block := childBatch 16 0 1263 3787 [Edge16S031.data25_34, Edge16S031.data25_35]
noncomputable def data0_2 : Block := childBatch 16 0 935 3787 [Edge16S031.data25_35, Edge16S031.data25_36]
noncomputable def data0_3 : Block := childBatch 16 0 753 3787 [Edge16S031.data25_36, Edge16S031.data25_37]
noncomputable def data0_4 : Block := childBatch 16 0 489 3787 [Edge16S031.data25_37, Edge16S031.data25_38]
noncomputable def data0_5 : Block := childBatch 16 0 191 3787 [Edge16S031.data25_38]
noncomputable def data0_6 : Block := childBatch 16 0 3978 3787 [Edge16S031.data25_38, Edge16S031.data25_39]
noncomputable def data0_7 : Block := childBatch 16 0 3660 3787 [Edge16S031.data25_39, Edge16S031.data25_40]
noncomputable def data0_8 : Block := childBatch 16 0 3224 3787 [Edge16S031.data25_40, Edge16S031.data25_41]
noncomputable def data0_9 : Block := childBatch 16 0 2774 3787 [Edge16S031.data25_41, Edge16S031.data25_42]
noncomputable def data0_10 : Block := childBatch 16 0 2389 3787 [Edge16S031.data25_42, Edge16S031.data25_43]

noncomputable def data1_0 : Block := childBatch 16 0 0 3923 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1228 3923 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 2652 3924 [data0_2, data0_3, data0_4]
noncomputable def data1_3 : Block := childBatch 16 0 900 3923 [data0_4, data0_5]
noncomputable def data1_4 : Block := childBatch 16 0 2017 3923 [data0_5, data0_6, data0_7]
noncomputable def data1_5 : Block := childBatch 16 0 23 3924 [data0_7, data0_8]
noncomputable def data1_6 : Block := childBatch 16 0 911 3923 [data0_8, data0_9]
noncomputable def data1_7 : Block := childBatch 16 0 1858 3924 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3969 [data1_0, data1_1, data1_2, data1_3, data1_4]
noncomputable def data2_1 : Block := childBatch 16 0 669 3970 [data1_4, data1_5, data1_6, data1_7]

noncomputable def data3_0 : Block := childBatch 16 0 0 524 [data2_0, data2_1]

noncomputable def data4_0 : Block := childBatch 16 0 0 7 [data3_0]

