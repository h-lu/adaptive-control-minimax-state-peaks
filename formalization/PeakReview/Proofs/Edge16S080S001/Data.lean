module

public import PeakReview.Proofs.Edge16S080.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3817 3929 [Edge16S080.data24_10, Edge16S080.data24_11]
noncomputable def data0_1 : Block := childBatch 16 0 3211 3930 [Edge16S080.data24_11, Edge16S080.data24_12]
noncomputable def data0_2 : Block := childBatch 16 0 2571 3929 [Edge16S080.data24_12, Edge16S080.data24_13]
noncomputable def data0_3 : Block := childBatch 16 0 1859 3930 [Edge16S080.data24_13, Edge16S080.data24_14]
noncomputable def data0_4 : Block := childBatch 16 0 993 3929 [Edge16S080.data24_14, Edge16S080.data24_15]
noncomputable def data0_5 : Block := childBatch 16 0 72 3930 [Edge16S080.data24_15]
noncomputable def data0_6 : Block := childBatch 16 0 4002 3929 [Edge16S080.data24_15, Edge16S080.data24_16]
noncomputable def data0_7 : Block := childBatch 16 0 3232 3930 [Edge16S080.data24_16, Edge16S080.data24_17]
noncomputable def data0_8 : Block := childBatch 16 0 2502 3929 [Edge16S080.data24_17, Edge16S080.data24_18]
noncomputable def data0_9 : Block := childBatch 16 0 1770 3930 [Edge16S080.data24_18, Edge16S080.data24_19]
noncomputable def data0_10 : Block := childBatch 16 0 922 3930 [Edge16S080.data24_19, Edge16S080.data24_20]

noncomputable def data1_0 : Block := childBatch 16 0 0 3872 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 307 3872 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 148 3872 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 64 3872 [data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3936 3872 [data0_3, data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 54 3873 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 228 3872 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 326 3872 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 325 3872 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 302 3872 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 135 3873 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3703 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1152 3703 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 2326 3703 [data1_2, data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 16 0 74 3703 [data1_4, data1_5]
noncomputable def data2_4 : Block := childBatch 16 0 578 3704 [data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 16 0 931 3703 [data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 16 0 1524 3703 [data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 16 0 2065 3703 [data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 2600 3704 [data1_9, data1_10]

noncomputable def data3_0 : Block := childBatch 16 0 0 3305 [data2_0, data2_1, data2_2]
noncomputable def data3_1 : Block := childBatch 16 0 891 3306 [data2_2, data2_3, data2_4]
noncomputable def data3_2 : Block := childBatch 16 0 1332 3305 [data2_4, data2_5, data2_6]
noncomputable def data3_3 : Block := childBatch 16 0 1475 3306 [data2_6, data2_7, data2_8]

noncomputable def data4_0 : Block := childBatch 16 0 0 1809 [data3_0, data3_1, data3_2, data3_3]

noncomputable def data5_0 : Block := childBatch 16 0 0 108 [data4_0]

