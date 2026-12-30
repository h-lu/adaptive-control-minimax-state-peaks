module

public import PeakReview.Proofs.Edge16S031.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3889 3787 [Edge16S031.data25_22, Edge16S031.data25_23]
noncomputable def data0_1 : Block := childBatch 16 0 3732 3787 [Edge16S031.data25_23, Edge16S031.data25_24]
noncomputable def data0_2 : Block := childBatch 16 0 3484 3787 [Edge16S031.data25_24, Edge16S031.data25_25]
noncomputable def data0_3 : Block := childBatch 16 0 3272 3787 [Edge16S031.data25_25, Edge16S031.data25_26]
noncomputable def data0_4 : Block := childBatch 16 0 3101 3787 [Edge16S031.data25_26, Edge16S031.data25_27]
noncomputable def data0_5 : Block := childBatch 16 0 2952 3787 [Edge16S031.data25_27, Edge16S031.data25_28]
noncomputable def data0_6 : Block := childBatch 16 0 2791 3787 [Edge16S031.data25_28, Edge16S031.data25_29]
noncomputable def data0_7 : Block := childBatch 16 0 2666 3787 [Edge16S031.data25_29, Edge16S031.data25_30]
noncomputable def data0_8 : Block := childBatch 16 0 2472 3787 [Edge16S031.data25_30, Edge16S031.data25_31]
noncomputable def data0_9 : Block := childBatch 16 0 2240 3787 [Edge16S031.data25_31, Edge16S031.data25_32]
noncomputable def data0_10 : Block := childBatch 16 0 1887 3787 [Edge16S031.data25_32, Edge16S031.data25_33]

noncomputable def data1_0 : Block := childBatch 16 0 0 3808 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1018 3808 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1893 3809 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 2447 3808 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 2979 3808 [data0_4, data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 16 0 83 3809 [data0_6, data0_7]
noncomputable def data1_6 : Block := childBatch 16 0 818 3808 [data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 16 0 1600 3808 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 16 0 2338 3809 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3660 [data1_0, data1_1, data1_2, data1_3]
noncomputable def data2_1 : Block := childBatch 16 0 374 3660 [data1_3, data1_4, data1_5]
noncomputable def data2_2 : Block := childBatch 16 0 1109 3661 [data1_5, data1_6, data1_7, data1_8]

noncomputable def data3_0 : Block := childBatch 16 0 0 1207 [data2_0, data2_1, data2_2]

noncomputable def data4_0 : Block := childBatch 16 0 0 14 [data3_0]

