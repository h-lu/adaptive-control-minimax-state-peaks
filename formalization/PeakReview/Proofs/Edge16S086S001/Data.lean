module

public import PeakReview.Proofs.Edge16S086.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 38 3762 [Edge16S086.data21_13, Edge16S086.data21_14]
noncomputable def data0_1 : Block := childBatch 16 0 243 3763 [Edge16S086.data21_14, Edge16S086.data21_15]
noncomputable def data0_2 : Block := childBatch 16 0 403 3763 [Edge16S086.data21_15, Edge16S086.data21_16]
noncomputable def data0_3 : Block := childBatch 16 0 497 3763 [Edge16S086.data21_16, Edge16S086.data21_17]
noncomputable def data0_4 : Block := childBatch 16 0 656 3763 [Edge16S086.data21_17, Edge16S086.data21_18]
noncomputable def data0_5 : Block := childBatch 16 0 797 3763 [Edge16S086.data21_18, Edge16S086.data21_19]
noncomputable def data0_6 : Block := childBatch 16 0 1069 3763 [Edge16S086.data21_19, Edge16S086.data21_20]
noncomputable def data0_7 : Block := childBatch 16 0 1321 3763 [Edge16S086.data21_20, Edge16S086.data21_21]
noncomputable def data0_8 : Block := childBatch 16 0 1561 3763 [Edge16S086.data21_21, Edge16S086.data21_22]
noncomputable def data0_9 : Block := childBatch 16 0 1720 3763 [Edge16S086.data21_22, Edge16S086.data21_23]
noncomputable def data0_10 : Block := childBatch 16 0 1602 3763 [Edge16S086.data21_23, Edge16S086.data21_24]
noncomputable def data0_11 : Block := childBatch 16 0 1497 3763 [Edge16S086.data21_24, Edge16S086.data21_25]

noncomputable def data1_0 : Block := childBatch 16 0 0 4025 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 326 4026 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 705 4026 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1073 4026 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 1460 4026 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 1853 4025 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 2364 4026 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 2794 4026 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 3181 4026 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 3306 4026 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 3516 4026 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 4007 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 4007 4008 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3542 4007 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3114 4008 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2694 4007 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2349 4008 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 2264 4007 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 2146 4008 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 1923 4007 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1513 4008 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 1019 4007 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 483 4008 [data1_10]

noncomputable def data3_0 : Block := childBatch 16 0 0 3845 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3845 3846 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3694 3846 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3517 3846 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 3167 3846 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 2979 3846 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 2840 3846 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 2568 3846 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 2198 3846 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 1706 3846 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 1248 3846 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 767 3846 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 449 3846 [data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3738 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 664 3738 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 1397 3738 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 2190 3738 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 2773 3738 [data3_4, data3_5, data3_6]
noncomputable def data4_5 : Block := childBatch 16 0 86 3739 [data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 16 0 630 3738 [data3_7, data3_8]
noncomputable def data4_7 : Block := childBatch 16 0 1108 3738 [data3_8, data3_9]
noncomputable def data4_8 : Block := childBatch 16 0 1662 3738 [data3_9, data3_10]
noncomputable def data4_9 : Block := childBatch 16 0 2214 3738 [data3_10, data3_11]
noncomputable def data4_10 : Block := childBatch 16 0 2802 3739 [data3_11, data3_12]

noncomputable def data5_0 : Block := childBatch 16 0 0 3966 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 881 3967 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 2101 3967 [data4_2, data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 16 0 412 3967 [data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 16 0 1423 3966 [data4_5, data4_6]
noncomputable def data5_5 : Block := childBatch 16 0 2503 3967 [data4_6, data4_7, data4_8]
noncomputable def data5_6 : Block := childBatch 16 0 405 3967 [data4_8, data4_9]
noncomputable def data5_7 : Block := childBatch 16 0 1448 3967 [data4_9, data4_10]

noncomputable def data6_0 : Block := childBatch 16 0 0 3431 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 841 3432 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 2147 3431 [data5_2, data5_3, data5_4]
noncomputable def data6_3 : Block := childBatch 16 0 1091 3432 [data5_4, data5_5, data5_6]
noncomputable def data6_4 : Block := childBatch 16 0 811 3432 [data5_6, data5_7]

noncomputable def data7_0 : Block := childBatch 16 0 0 3386 [data6_0, data6_1, data6_2, data6_3, data6_4]

noncomputable def data8_0 : Block := childBatch 16 0 0 690 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 195 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 11 [data9_0]

