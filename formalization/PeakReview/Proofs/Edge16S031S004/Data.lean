module

public import PeakReview.Proofs.Edge16S031.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2012 3787 [Edge16S031.data25_43, Edge16S031.data25_44]
noncomputable def data0_1 : Block := childBatch 16 0 1719 3787 [Edge16S031.data25_44, Edge16S031.data25_45]
noncomputable def data0_2 : Block := childBatch 16 0 1077 3787 [Edge16S031.data25_45, Edge16S031.data25_46]
noncomputable def data0_3 : Block := childBatch 16 0 709 3787 [Edge16S031.data25_46, Edge16S031.data25_47]
noncomputable def data0_4 : Block := childBatch 16 0 508 3787 [Edge16S031.data25_47, Edge16S031.data25_48]
noncomputable def data0_5 : Block := childBatch 16 0 385 3787 [Edge16S031.data25_48, Edge16S031.data25_49]
noncomputable def data0_6 : Block := childBatch 16 0 281 3787 [Edge16S031.data25_49, Edge16S031.data25_50]
noncomputable def data0_7 : Block := childBatch 16 0 78 3787 [Edge16S031.data25_50]
noncomputable def data0_8 : Block := childBatch 16 0 3865 3787 [Edge16S031.data25_50, Edge16S031.data25_51]
noncomputable def data0_9 : Block := childBatch 16 0 3568 3787 [Edge16S031.data25_51, Edge16S031.data25_52]
noncomputable def data0_10 : Block := childBatch 16 0 3594 3787 [Edge16S031.data25_52, Edge16S031.data25_53]

noncomputable def data1_0 : Block := childBatch 16 0 0 3744 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 716 3745 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1490 3745 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 2361 3745 [data0_3, data0_4, data0_5]
noncomputable def data1_4 : Block := childBatch 16 0 576 3744 [data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 16 0 1812 3745 [data0_6, data0_7, data0_8]
noncomputable def data1_6 : Block := childBatch 16 0 461 3745 [data0_8, data0_9]
noncomputable def data1_7 : Block := childBatch 16 0 1577 3745 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 2740 [data1_0, data1_1, data1_2]
noncomputable def data2_1 : Block := childBatch 16 0 438 2740 [data1_2, data1_3, data1_4]
noncomputable def data2_2 : Block := childBatch 16 0 819 2740 [data1_4, data1_5, data1_6, data1_7]

noncomputable def data3_0 : Block := childBatch 16 0 0 653 [data2_0, data2_1, data2_2]

