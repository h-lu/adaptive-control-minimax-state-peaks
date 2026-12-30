module

public import PeakReview.Proofs.Edge16S020.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 625 3751 [Edge16S020.data22_12, Edge16S020.data22_13]
noncomputable def data0_1 : Block := childBatch 16 0 367 3751 [Edge16S020.data22_13, Edge16S020.data22_14]
noncomputable def data0_2 : Block := childBatch 16 0 195 3751 [Edge16S020.data22_14]
noncomputable def data0_3 : Block := childBatch 16 0 3946 3751 [Edge16S020.data22_14, Edge16S020.data22_15]
noncomputable def data0_4 : Block := childBatch 16 0 3606 3751 [Edge16S020.data22_15, Edge16S020.data22_16]
noncomputable def data0_5 : Block := childBatch 16 0 3288 3751 [Edge16S020.data22_16, Edge16S020.data22_17]
noncomputable def data0_6 : Block := childBatch 16 0 2990 3751 [Edge16S020.data22_17, Edge16S020.data22_18]
noncomputable def data0_7 : Block := childBatch 16 0 2692 3751 [Edge16S020.data22_18, Edge16S020.data22_19]
noncomputable def data0_8 : Block := childBatch 16 0 2342 3751 [Edge16S020.data22_19, Edge16S020.data22_20]
noncomputable def data0_9 : Block := childBatch 16 0 2094 3751 [Edge16S020.data22_20, Edge16S020.data22_21]
noncomputable def data0_10 : Block := childBatch 16 0 1953 3751 [Edge16S020.data22_21, Edge16S020.data22_22]
noncomputable def data0_11 : Block := childBatch 16 0 1755 3751 [Edge16S020.data22_22, Edge16S020.data22_23]
noncomputable def data0_12 : Block := childBatch 16 0 1565 3752 [Edge16S020.data22_23, Edge16S020.data22_24]

noncomputable def data1_0 : Block := childBatch 16 0 0 4002 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 419 4003 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 636 4002 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1002 4003 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 1193 4002 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 1351 4003 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 1498 4002 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 1661 4003 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 1859 4002 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 2091 4003 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 2458 4002 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 2961 4003 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3982 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3982 3982 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3568 3982 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3210 3982 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2896 3982 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2576 3982 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 2168 3982 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 1738 3982 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 1444 3982 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1154 3982 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 832 3982 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 531 3982 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 309 3982 [data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3992 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3992 3992 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3752 3992 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3497 3992 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 3047 3992 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 2551 3992 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 2152 3992 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 1760 3992 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 1514 3992 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 1312 3992 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 1037 3992 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 785 3992 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 596 3992 [data2_11, data2_12]
noncomputable def data3_13 : Block := childBatch 16 0 287 3993 [data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 4030 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 96 4031 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 464 4031 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 951 4031 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 1208 4031 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 1721 4031 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 2172 4031 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 2882 4031 [data3_7, data3_8, data3_9]
noncomputable def data4_8 : Block := childBatch 16 0 289 4031 [data3_9, data3_10]
noncomputable def data4_9 : Block := childBatch 16 0 976 4031 [data3_10, data3_11]
noncomputable def data4_10 : Block := childBatch 16 0 1605 4031 [data3_11, data3_12]
noncomputable def data4_11 : Block := childBatch 16 0 2249 4031 [data3_12, data3_13]

noncomputable def data5_0 : Block := childBatch 16 0 0 3639 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 579 3639 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 1322 3639 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 1942 3639 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 16 0 2323 3639 [data4_4, data4_5, data4_6]
noncomputable def data5_5 : Block := childBatch 16 0 21 3639 [data4_6, data4_7]
noncomputable def data5_6 : Block := childBatch 16 0 1037 3639 [data4_7, data4_8]
noncomputable def data5_7 : Block := childBatch 16 0 2185 3639 [data4_8, data4_9, data4_10]
noncomputable def data5_8 : Block := childBatch 16 0 930 3640 [data4_10, data4_11]

noncomputable def data6_0 : Block := childBatch 16 0 0 3381 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1529 3382 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 16 0 768 3382 [data5_3, data5_4, data5_5]
noncomputable def data6_3 : Block := childBatch 16 0 718 3382 [data5_5, data5_6, data5_7, data5_8]

noncomputable def data7_0 : Block := childBatch 16 0 0 2209 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 745 2209 [data6_1, data6_2, data6_3]

noncomputable def data8_0 : Block := childBatch 16 0 0 1300 [data7_0, data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 218 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 28 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 3 [data10_0]

