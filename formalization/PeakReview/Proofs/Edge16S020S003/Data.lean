module

public import PeakReview.Proofs.Edge16S020.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2555 3751 [Edge16S020.data22_36, Edge16S020.data22_37]
noncomputable def data0_1 : Block := childBatch 16 0 2243 3751 [Edge16S020.data22_37, Edge16S020.data22_38]
noncomputable def data0_2 : Block := childBatch 16 0 1732 3751 [Edge16S020.data22_38, Edge16S020.data22_39]
noncomputable def data0_3 : Block := childBatch 16 0 1248 3751 [Edge16S020.data22_39, Edge16S020.data22_40]
noncomputable def data0_4 : Block := childBatch 16 0 848 3751 [Edge16S020.data22_40, Edge16S020.data22_41]
noncomputable def data0_5 : Block := childBatch 16 0 556 3751 [Edge16S020.data22_41, Edge16S020.data22_42]
noncomputable def data0_6 : Block := childBatch 16 0 216 3751 [Edge16S020.data22_42]
noncomputable def data0_7 : Block := childBatch 16 0 3967 3751 [Edge16S020.data22_42, Edge16S020.data22_43]
noncomputable def data0_8 : Block := childBatch 16 0 3640 3751 [Edge16S020.data22_43, Edge16S020.data22_44]
noncomputable def data0_9 : Block := childBatch 16 0 3260 3751 [Edge16S020.data22_44, Edge16S020.data22_45]
noncomputable def data0_10 : Block := childBatch 16 0 2862 3751 [Edge16S020.data22_45, Edge16S020.data22_46]
noncomputable def data0_11 : Block := childBatch 16 0 2539 3751 [Edge16S020.data22_46, Edge16S020.data22_47]
noncomputable def data0_12 : Block := childBatch 16 0 2214 3752 [Edge16S020.data22_47, Edge16S020.data22_48]

noncomputable def data1_0 : Block := childBatch 16 0 0 3767 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3767 3768 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3547 3767 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3363 3768 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3141 3768 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2716 3767 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2272 3768 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 1952 3768 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1642 3767 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1285 3768 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 847 3768 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 507 3767 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 280 3768 [data0_11, data0_12]
noncomputable def data1_13 : Block := childBatch 16 0 112 3768 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3974 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3974 3974 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3803 3974 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3628 3974 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3360 3975 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 3117 3974 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 2714 3974 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 2189 3974 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 1795 3974 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1467 3975 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 968 3974 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 608 3974 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 283 3974 [data1_11, data1_12]
noncomputable def data2_13 : Block := childBatch 16 0 8 3974 [data1_12]
noncomputable def data2_14 : Block := childBatch 16 0 3982 3975 [data1_12, data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3935 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3935 3936 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3612 3936 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3201 3936 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 2867 3936 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 2543 3936 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 2283 3936 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 2195 3936 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 1937 3935 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 1758 3936 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 1506 3936 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 1223 3936 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 1091 3936 [data2_11, data2_12]
noncomputable def data3_13 : Block := childBatch 16 0 772 3936 [data2_12, data2_13]
noncomputable def data3_14 : Block := childBatch 16 0 449 3936 [data2_13, data2_14]
noncomputable def data3_15 : Block := childBatch 16 0 322 3936 [data2_14]

noncomputable def data4_0 : Block := childBatch 16 0 0 3923 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 492 3924 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 1024 3924 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 1655 3924 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 2416 3924 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 3209 3924 [data3_5, data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 16 0 358 3924 [data3_7, data3_8]
noncomputable def data4_7 : Block := childBatch 16 0 835 3924 [data3_8, data3_9]
noncomputable def data4_8 : Block := childBatch 16 0 1365 3924 [data3_9, data3_10]
noncomputable def data4_9 : Block := childBatch 16 0 1975 3924 [data3_10, data3_11]
noncomputable def data4_10 : Block := childBatch 16 0 2402 3924 [data3_11, data3_12]
noncomputable def data4_11 : Block := childBatch 16 0 2710 3924 [data3_12, data3_13]
noncomputable def data4_12 : Block := childBatch 16 0 2940 3924 [data3_13, data3_14]
noncomputable def data4_13 : Block := childBatch 16 0 3205 3924 [data3_14, data3_15]

noncomputable def data5_0 : Block := childBatch 16 0 0 3696 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1360 3696 [data4_1, data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 16 0 212 3697 [data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 16 0 1690 3696 [data4_4, data4_5, data4_6]
noncomputable def data5_4 : Block := childBatch 16 0 960 3696 [data4_6, data4_7, data4_8]
noncomputable def data5_5 : Block := childBatch 16 0 251 3697 [data4_8, data4_9]
noncomputable def data5_6 : Block := childBatch 16 0 1502 3696 [data4_9, data4_10, data4_11]
noncomputable def data5_7 : Block := childBatch 16 0 385 3696 [data4_11, data4_12]
noncomputable def data5_8 : Block := childBatch 16 0 1642 3697 [data4_12, data4_13]

noncomputable def data6_0 : Block := childBatch 16 0 0 3562 [data5_0, data5_1, data5_2]
noncomputable def data6_1 : Block := childBatch 16 0 601 3563 [data5_2, data5_3, data5_4]
noncomputable def data6_2 : Block := childBatch 16 0 1247 3563 [data5_4, data5_5, data5_6, data5_7]
noncomputable def data6_3 : Block := childBatch 16 0 150 3563 [data5_7, data5_8]

noncomputable def data7_0 : Block := childBatch 16 0 0 2087 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 16 0 211 2088 [data6_2, data6_3]

noncomputable def data8_0 : Block := childBatch 16 0 0 696 [data7_0, data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 33 [data8_0]

