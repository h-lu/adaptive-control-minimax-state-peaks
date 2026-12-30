module

public import PeakReview.Proofs.Edge16S026.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 806 3730 [Edge16S026.data24_11]
noncomputable def data0_1 : Block := childBatch 16 0 4536 3730 [Edge16S026.data24_11, Edge16S026.data24_12]
noncomputable def data0_2 : Block := childBatch 16 0 3466 3731 [Edge16S026.data24_12, Edge16S026.data24_13]
noncomputable def data0_3 : Block := childBatch 16 0 2583 3730 [Edge16S026.data24_13, Edge16S026.data24_14]
noncomputable def data0_4 : Block := childBatch 16 0 1776 3731 [Edge16S026.data24_14, Edge16S026.data24_15]
noncomputable def data0_5 : Block := childBatch 16 0 993 3730 [Edge16S026.data24_15, Edge16S026.data24_16]
noncomputable def data0_6 : Block := childBatch 16 0 233 3730 [Edge16S026.data24_16]
noncomputable def data0_7 : Block := childBatch 16 0 3963 3731 [Edge16S026.data24_16, Edge16S026.data24_17]
noncomputable def data0_8 : Block := childBatch 16 0 3003 3730 [Edge16S026.data24_17, Edge16S026.data24_18]
noncomputable def data0_9 : Block := childBatch 16 0 2212 3731 [Edge16S026.data24_18, Edge16S026.data24_19]
noncomputable def data0_10 : Block := childBatch 16 0 1181 3730 [Edge16S026.data24_19, Edge16S026.data24_20]
noncomputable def data0_11 : Block := childBatch 16 0 82 3731 [Edge16S026.data24_20]

noncomputable def data1_0 : Block := childBatch 16 0 0 3806 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 81 3807 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 207 3807 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 282 3807 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 363 3806 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 361 3807 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 312 3807 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 537 3807 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 497 3806 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 417 3807 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 304 3807 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 159 3807 [data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3666 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 663 3666 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 941 3666 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1310 3667 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1689 3666 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 1999 3666 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 2232 3666 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 2617 3667 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 2891 3666 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 3093 3666 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 3246 3667 [data1_10, data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3742 [data2_0, data2_1, data2_2]
noncomputable def data3_1 : Block := childBatch 16 0 1085 3742 [data2_2, data2_3, data2_4, data2_5]
noncomputable def data3_2 : Block := childBatch 16 0 791 3742 [data2_5, data2_6, data2_7]
noncomputable def data3_3 : Block := childBatch 16 0 1335 3742 [data2_7, data2_8, data2_9]
noncomputable def data3_4 : Block := childBatch 16 0 918 3742 [data2_9, data2_10]

noncomputable def data4_0 : Block := childBatch 16 0 0 3560 [data3_0, data3_1, data3_2, data3_3]
noncomputable def data4_1 : Block := childBatch 16 0 239 3561 [data3_3, data3_4]

noncomputable def data5_0 : Block := childBatch 16 0 0 2268 [data4_0, data4_1]

noncomputable def data6_0 : Block := childBatch 16 0 0 353 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 22 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 1 [data7_0]

