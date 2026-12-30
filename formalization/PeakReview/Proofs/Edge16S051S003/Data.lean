module

public import PeakReview.Proofs.Edge16S051.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4008 3987 [Edge16S051.data24_25, Edge16S051.data24_26]
noncomputable def data0_1 : Block := childBatch 16 0 3253 3988 [Edge16S051.data24_26, Edge16S051.data24_27]
noncomputable def data0_2 : Block := childBatch 16 0 2776 3988 [Edge16S051.data24_27, Edge16S051.data24_28]
noncomputable def data0_3 : Block := childBatch 16 0 2332 3988 [Edge16S051.data24_28, Edge16S051.data24_29]
noncomputable def data0_4 : Block := childBatch 16 0 1901 3988 [Edge16S051.data24_29, Edge16S051.data24_30]
noncomputable def data0_5 : Block := childBatch 16 0 1374 3988 [Edge16S051.data24_30, Edge16S051.data24_31]
noncomputable def data0_6 : Block := childBatch 16 0 916 3988 [Edge16S051.data24_31, Edge16S051.data24_32]
noncomputable def data0_7 : Block := childBatch 16 0 430 3988 [Edge16S051.data24_32, Edge16S051.data24_33]
noncomputable def data0_8 : Block := childBatch 16 0 152 3988 [Edge16S051.data24_33]
noncomputable def data0_9 : Block := childBatch 16 0 4140 3988 [Edge16S051.data24_33, Edge16S051.data24_34]
noncomputable def data0_10 : Block := childBatch 16 0 3674 3988 [Edge16S051.data24_34, Edge16S051.data24_35]

noncomputable def data1_0 : Block := childBatch 16 0 0 3883 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3883 3883 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 2769 3884 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2037 3883 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 1430 3883 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 763 3884 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 4 3883 [data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 3887 3884 [data0_5, data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 3120 3883 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 2424 3883 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 1749 3884 [data0_8, data0_9]
noncomputable def data1_11 : Block := childBatch 16 0 1202 3883 [data0_9, data0_10]
noncomputable def data1_12 : Block := childBatch 16 0 534 3884 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3970 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3970 3970 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3696 3970 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3468 3970 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3470 3970 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 3534 3970 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 3479 3971 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 3425 3970 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 3196 3970 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 3115 3970 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 3122 3970 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 3178 3970 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 3323 3971 [data1_11, data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3754 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 472 3754 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 1003 3755 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 1417 3754 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 1990 3755 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 2691 3754 [data2_5, data2_6, data2_7]
noncomputable def data3_6 : Block := childBatch 16 0 287 3755 [data2_7, data2_8]
noncomputable def data3_7 : Block := childBatch 16 0 752 3754 [data2_8, data2_9]
noncomputable def data3_8 : Block := childBatch 16 0 1227 3755 [data2_9, data2_10]
noncomputable def data3_9 : Block := childBatch 16 0 1626 3754 [data2_10, data2_11]
noncomputable def data3_10 : Block := childBatch 16 0 2187 3755 [data2_11, data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 3425 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 115 3426 [data3_2, data3_3, data3_4]
noncomputable def data4_2 : Block := childBatch 16 0 247 3426 [data3_4, data3_5, data3_6]
noncomputable def data4_3 : Block := childBatch 16 0 497 3426 [data3_6, data3_7, data3_8]
noncomputable def data4_4 : Block := childBatch 16 0 878 3426 [data3_8, data3_9, data3_10]

noncomputable def data5_0 : Block := childBatch 16 0 0 3398 [data4_0, data4_1, data4_2, data4_3, data4_4]

noncomputable def data6_0 : Block := childBatch 16 0 0 1093 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 398 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 366 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 203 [data8_0]

