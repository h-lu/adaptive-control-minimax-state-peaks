module

public import PeakReview.Proofs.Edge16S089.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3044 3847 [Edge16S089.data22_11, Edge16S089.data22_12, Edge16S089.data22_13]
noncomputable def data0_1 : Block := childBatch 16 0 28 3847 [Edge16S089.data22_13, Edge16S089.data22_14]
noncomputable def data0_2 : Block := childBatch 16 0 426 3847 [Edge16S089.data22_14, Edge16S089.data22_15]
noncomputable def data0_3 : Block := childBatch 16 0 750 3847 [Edge16S089.data22_15, Edge16S089.data22_16]
noncomputable def data0_4 : Block := childBatch 16 0 954 3847 [Edge16S089.data22_16, Edge16S089.data22_17]
noncomputable def data0_5 : Block := childBatch 16 0 1224 3847 [Edge16S089.data22_17, Edge16S089.data22_18]
noncomputable def data0_6 : Block := childBatch 16 0 1573 3847 [Edge16S089.data22_18, Edge16S089.data22_19]
noncomputable def data0_7 : Block := childBatch 16 0 1753 3847 [Edge16S089.data22_19, Edge16S089.data22_20]
noncomputable def data0_8 : Block := childBatch 16 0 1882 3847 [Edge16S089.data22_20, Edge16S089.data22_21]
noncomputable def data0_9 : Block := childBatch 16 0 1965 3847 [Edge16S089.data22_21, Edge16S089.data22_22]
noncomputable def data0_10 : Block := childBatch 16 0 1964 3848 [Edge16S089.data22_22, Edge16S089.data22_23]

noncomputable def data1_0 : Block := childBatch 16 0 0 3843 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3843 3843 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3716 3843 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3465 3843 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3037 3843 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2518 3843 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 1972 3843 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 1598 3843 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1135 3843 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 841 3843 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 532 3843 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 314 3843 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3805 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 484 3805 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 638 3805 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 551 3806 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 479 3805 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 420 3805 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 353 3805 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 356 3806 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 238 3805 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 168 3805 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 1 3805 [data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 3806 3806 [data1_10, data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3826 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 997 3827 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 1873 3826 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 2631 3827 [data2_3, data2_4, data2_5]
noncomputable def data3_4 : Block := childBatch 16 0 533 3826 [data2_5, data2_6]
noncomputable def data3_5 : Block := childBatch 16 0 1370 3827 [data2_6, data2_7]
noncomputable def data3_6 : Block := childBatch 16 0 1957 3826 [data2_7, data2_8]
noncomputable def data3_7 : Block := childBatch 16 0 2388 3827 [data2_8, data2_9]
noncomputable def data3_8 : Block := childBatch 16 0 2807 3826 [data2_9, data2_10]
noncomputable def data3_9 : Block := childBatch 16 0 3169 3827 [data2_10, data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3591 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1138 3591 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 2176 3592 [data3_2, data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 16 0 399 3591 [data3_4, data3_5]
noncomputable def data4_4 : Block := childBatch 16 0 1329 3591 [data3_5, data3_6]
noncomputable def data4_5 : Block := childBatch 16 0 1962 3592 [data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 16 0 2428 3591 [data3_7, data3_8]
noncomputable def data4_7 : Block := childBatch 16 0 2745 3592 [data3_8, data3_9]

noncomputable def data5_0 : Block := childBatch 16 0 0 3745 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 16 0 379 3745 [data4_2, data4_3, data4_4]
noncomputable def data5_2 : Block := childBatch 16 0 360 3745 [data4_4, data4_5, data4_6]
noncomputable def data5_3 : Block := childBatch 16 0 327 3746 [data4_6, data4_7]

noncomputable def data6_0 : Block := childBatch 16 0 0 2397 [data5_0, data5_1, data5_2]
noncomputable def data6_1 : Block := childBatch 16 0 64 2398 [data5_2, data5_3]

noncomputable def data7_0 : Block := childBatch 16 0 0 692 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 113 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 1 [data8_0]

