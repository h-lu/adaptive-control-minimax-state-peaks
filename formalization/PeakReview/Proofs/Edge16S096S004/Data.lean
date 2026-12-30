module

public import PeakReview.Proofs.Edge16S096.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 896 4003 [Edge16S096.data23_42]
noncomputable def data0_1 : Block := childBatch 16 0 4899 4003 [Edge16S096.data23_42, Edge16S096.data23_43]
noncomputable def data0_2 : Block := childBatch 16 0 3818 4004 [Edge16S096.data23_43, Edge16S096.data23_44]
noncomputable def data0_3 : Block := childBatch 16 0 2734 4003 [Edge16S096.data23_44, Edge16S096.data23_45]
noncomputable def data0_4 : Block := childBatch 16 0 1570 4003 [Edge16S096.data23_45, Edge16S096.data23_46]
noncomputable def data0_5 : Block := childBatch 16 0 370 4004 [Edge16S096.data23_46]
noncomputable def data0_6 : Block := childBatch 16 0 4374 4003 [Edge16S096.data23_46, Edge16S096.data23_47]
noncomputable def data0_7 : Block := childBatch 16 0 3314 4003 [Edge16S096.data23_47, Edge16S096.data23_48]
noncomputable def data0_8 : Block := childBatch 16 0 2188 4004 [Edge16S096.data23_48, Edge16S096.data23_49]
noncomputable def data0_9 : Block := childBatch 16 0 1255 4003 [Edge16S096.data23_49, Edge16S096.data23_50]
noncomputable def data0_10 : Block := childBatch 16 0 143 4004 [Edge16S096.data23_50]

noncomputable def data1_0 : Block := childBatch 16 0 0 3974 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3974 3975 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3044 3975 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2037 3975 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 1006 3974 [data0_3]
noncomputable def data1_5 : Block := childBatch 16 0 4980 3975 [data0_3, data0_4]
noncomputable def data1_6 : Block := childBatch 16 0 3894 3975 [data0_4, data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 2857 3975 [data0_5, data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 1673 3975 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 434 3974 [data0_7]
noncomputable def data1_10 : Block := childBatch 16 0 4408 3975 [data0_7, data0_8]
noncomputable def data1_11 : Block := childBatch 16 0 3384 3975 [data0_8, data0_9]
noncomputable def data1_12 : Block := childBatch 16 0 2328 3975 [data0_9, data0_10]
noncomputable def data1_13 : Block := childBatch 16 0 1175 3975 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3944 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3944 3944 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3108 3944 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 2245 3945 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 1360 3944 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 432 3944 [data1_4]
noncomputable def data2_6 : Block := childBatch 16 0 4376 3945 [data1_4, data1_5]
noncomputable def data2_7 : Block := childBatch 16 0 3684 3944 [data1_5, data1_6]
noncomputable def data2_8 : Block := childBatch 16 0 2955 3944 [data1_6, data1_7]
noncomputable def data2_9 : Block := childBatch 16 0 2136 3944 [data1_7, data1_8]
noncomputable def data2_10 : Block := childBatch 16 0 1295 3945 [data1_8, data1_9]
noncomputable def data2_11 : Block := childBatch 16 0 346 3944 [data1_9]
noncomputable def data2_12 : Block := childBatch 16 0 4290 3944 [data1_9, data1_10]
noncomputable def data2_13 : Block := childBatch 16 0 3567 3945 [data1_10, data1_11]
noncomputable def data2_14 : Block := childBatch 16 0 2790 3944 [data1_11, data1_12]
noncomputable def data2_15 : Block := childBatch 16 0 1924 3944 [data1_12, data1_13]
noncomputable def data2_16 : Block := childBatch 16 0 906 3945 [data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3965 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3965 3966 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3827 3966 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3736 3966 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 3399 3966 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 3120 3966 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 2706 3966 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 2405 3966 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 1908 3966 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 1602 3966 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 1388 3966 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 1070 3966 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 703 3966 [data2_11, data2_12]
noncomputable def data3_13 : Block := childBatch 16 0 659 3966 [data2_12, data2_13]
noncomputable def data3_14 : Block := childBatch 16 0 503 3966 [data2_13, data2_14]
noncomputable def data3_15 : Block := childBatch 16 0 335 3966 [data2_14, data2_15]
noncomputable def data3_16 : Block := childBatch 16 0 259 3966 [data2_15, data2_16]
noncomputable def data3_17 : Block := childBatch 16 0 93 3966 [data2_16]

noncomputable def data4_0 : Block := childBatch 16 0 0 3873 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 545 3873 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 1203 3873 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 1864 3873 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 2366 3874 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 2912 3873 [data3_5, data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 16 0 1 3873 [data3_7, data3_8]
noncomputable def data4_7 : Block := childBatch 16 0 507 3873 [data3_8, data3_9]
noncomputable def data4_8 : Block := childBatch 16 0 1109 3873 [data3_9, data3_10]
noncomputable def data4_9 : Block := childBatch 16 0 1730 3874 [data3_10, data3_11]
noncomputable def data4_10 : Block := childBatch 16 0 2398 3873 [data3_11, data3_12]
noncomputable def data4_11 : Block := childBatch 16 0 3079 3873 [data3_12, data3_13, data3_14]
noncomputable def data4_12 : Block := childBatch 16 0 462 3873 [data3_14, data3_15]
noncomputable def data4_13 : Block := childBatch 16 0 1227 3873 [data3_15, data3_16]
noncomputable def data4_14 : Block := childBatch 16 0 2030 3874 [data3_16, data3_17]

noncomputable def data5_0 : Block := childBatch 16 0 0 3933 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1058 3933 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 2089 3933 [data4_2, data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 16 0 261 3933 [data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 16 0 1391 3933 [data4_5, data4_6]
noncomputable def data5_5 : Block := childBatch 16 0 2463 3934 [data4_6, data4_7, data4_8]
noncomputable def data5_6 : Block := childBatch 16 0 223 3933 [data4_8, data4_9]
noncomputable def data5_7 : Block := childBatch 16 0 1054 3933 [data4_9, data4_10]
noncomputable def data5_8 : Block := childBatch 16 0 2120 3933 [data4_10, data4_11, data4_12]
noncomputable def data5_9 : Block := childBatch 16 0 301 3933 [data4_12, data4_13]
noncomputable def data5_10 : Block := childBatch 16 0 1442 3934 [data4_13, data4_14]

noncomputable def data6_0 : Block := childBatch 16 0 0 3798 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1844 3798 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 16 0 1314 3798 [data5_3, data5_4, data5_5]
noncomputable def data6_3 : Block := childBatch 16 0 911 3798 [data5_5, data5_6, data5_7]
noncomputable def data6_4 : Block := childBatch 16 0 544 3798 [data5_7, data5_8, data5_9]
noncomputable def data6_5 : Block := childBatch 16 0 75 3798 [data5_9, data5_10]

noncomputable def data7_0 : Block := childBatch 16 0 0 2717 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 16 0 183 2717 [data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 16 0 1388 2718 [data6_3, data6_4, data6_5]

noncomputable def data8_0 : Block := childBatch 16 0 0 2861 [data7_0, data7_1, data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 577 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 23 [data9_0]

