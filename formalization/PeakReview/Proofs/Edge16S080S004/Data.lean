module

public import PeakReview.Proofs.Edge16S080.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3021 3929 [Edge16S080.data24_37, Edge16S080.data24_38]
noncomputable def data0_1 : Block := childBatch 16 0 1858 3930 [Edge16S080.data24_38, Edge16S080.data24_39]
noncomputable def data0_2 : Block := childBatch 16 0 741 3929 [Edge16S080.data24_39]
noncomputable def data0_3 : Block := childBatch 16 0 4670 3930 [Edge16S080.data24_39, Edge16S080.data24_40]
noncomputable def data0_4 : Block := childBatch 16 0 3552 3929 [Edge16S080.data24_40, Edge16S080.data24_41]
noncomputable def data0_5 : Block := childBatch 16 0 2412 3930 [Edge16S080.data24_41, Edge16S080.data24_42]
noncomputable def data0_6 : Block := childBatch 16 0 1296 3929 [Edge16S080.data24_42, Edge16S080.data24_43]
noncomputable def data0_7 : Block := childBatch 16 0 107 3930 [Edge16S080.data24_43]
noncomputable def data0_8 : Block := childBatch 16 0 4037 3929 [Edge16S080.data24_43, Edge16S080.data24_44]
noncomputable def data0_9 : Block := childBatch 16 0 2660 3930 [Edge16S080.data24_44, Edge16S080.data24_45]
noncomputable def data0_10 : Block := childBatch 16 0 1366 3930 [Edge16S080.data24_45]

noncomputable def data1_0 : Block := childBatch 16 0 0 3808 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3808 3808 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3122 3808 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2480 3809 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 1783 3808 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 1130 3808 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 420 3809 [data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 4229 3808 [data0_5, data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 3524 3808 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 2872 3809 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 2156 3808 [data0_8, data0_9]
noncomputable def data1_11 : Block := childBatch 16 0 1474 3808 [data0_9, data0_10]
noncomputable def data1_12 : Block := childBatch 16 0 842 3809 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3740 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 51 3740 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 122 3740 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 244 3740 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 391 3740 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 531 3740 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 565 3741 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 703 3740 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 784 3740 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 671 3740 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 521 3740 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 429 3740 [data1_11, data1_12]
noncomputable def data2_12 : Block := childBatch 16 0 270 3741 [data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3748 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1883 3749 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 1824 3749 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 1801 3748 [data2_5, data2_6, data2_7]
noncomputable def data3_4 : Block := childBatch 16 0 1628 3749 [data2_7, data2_8, data2_9]
noncomputable def data3_5 : Block := childBatch 16 0 1384 3749 [data2_9, data2_10, data2_11]
noncomputable def data3_6 : Block := childBatch 16 0 866 3749 [data2_11, data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 2891 [data3_0, data3_1, data3_2, data3_3, data3_4, data3_5, data3_6]

noncomputable def data5_0 : Block := childBatch 16 0 0 100 [data4_0]

