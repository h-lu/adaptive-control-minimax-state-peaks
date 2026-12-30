module

public import PeakReview.Proofs.Edge16S089.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 425 3847 [Edge16S089.data22_46, Edge16S089.data22_47]
noncomputable def data0_1 : Block := childBatch 16 0 558 3847 [Edge16S089.data22_47, Edge16S089.data22_48]
noncomputable def data0_2 : Block := childBatch 16 0 633 3847 [Edge16S089.data22_48, Edge16S089.data22_49]
noncomputable def data0_3 : Block := childBatch 16 0 536 3847 [Edge16S089.data22_49, Edge16S089.data22_50]
noncomputable def data0_4 : Block := childBatch 16 0 437 3847 [Edge16S089.data22_50, Edge16S089.data22_51]
noncomputable def data0_5 : Block := childBatch 16 0 190 3847 [Edge16S089.data22_51]
noncomputable def data0_6 : Block := childBatch 16 0 4037 3847 [Edge16S089.data22_51, Edge16S089.data22_52]
noncomputable def data0_7 : Block := childBatch 16 0 3808 3847 [Edge16S089.data22_52, Edge16S089.data22_53]
noncomputable def data0_8 : Block := childBatch 16 0 3695 3847 [Edge16S089.data22_53, Edge16S089.data22_54]
noncomputable def data0_9 : Block := childBatch 16 0 3751 3847 [Edge16S089.data22_54, Edge16S089.data22_55, Edge16S089.data22_56]
noncomputable def data0_10 : Block := childBatch 16 0 4 3848 [Edge16S089.data22_56]

noncomputable def data1_0 : Block := childBatch 16 0 0 3802 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3802 3803 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3505 3802 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3212 3803 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2978 3802 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2638 3803 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2275 3803 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 2022 3802 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1688 3803 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1187 3802 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 906 3803 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 449 3803 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3992 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3992 3993 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3465 3992 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 2969 3993 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2296 3992 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 1666 3993 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 982 3992 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 321 3993 [data1_6]
noncomputable def data2_8 : Block := childBatch 16 0 4314 3992 [data1_6, data1_7]
noncomputable def data2_9 : Block := childBatch 16 0 3611 3993 [data1_7, data1_8]
noncomputable def data2_10 : Block := childBatch 16 0 2966 3992 [data1_8, data1_9]
noncomputable def data2_11 : Block := childBatch 16 0 2215 3993 [data1_9, data1_10]
noncomputable def data2_12 : Block := childBatch 16 0 1415 3992 [data1_10, data1_11]
noncomputable def data2_13 : Block := childBatch 16 0 797 3993 [data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3918 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3918 3918 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3695 3918 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3722 3918 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 3512 3918 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 3277 3918 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 3057 3918 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 2905 3918 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 2668 3918 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 2403 3918 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 1998 3918 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 1452 3918 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 906 3918 [data2_11, data2_12]
noncomputable def data3_13 : Block := childBatch 16 0 540 3918 [data2_12, data2_13]
noncomputable def data3_14 : Block := childBatch 16 0 253 3919 [data2_13]

noncomputable def data4_0 : Block := childBatch 16 0 0 3776 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 121 3776 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 712 3776 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 1265 3776 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 1906 3776 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 2442 3776 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 3047 3776 [data3_6, data3_7, data3_8]
noncomputable def data4_7 : Block := childBatch 16 0 459 3776 [data3_8, data3_9]
noncomputable def data4_8 : Block := childBatch 16 0 1187 3776 [data3_9, data3_10]
noncomputable def data4_9 : Block := childBatch 16 0 1735 3776 [data3_10, data3_11]
noncomputable def data4_10 : Block := childBatch 16 0 2215 3776 [data3_11, data3_12]
noncomputable def data4_11 : Block := childBatch 16 0 2719 3776 [data3_12, data3_13]
noncomputable def data4_12 : Block := childBatch 16 0 3112 3776 [data3_13, data3_14]

noncomputable def data5_0 : Block := childBatch 16 0 0 3878 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1386 3878 [data4_1, data4_2, data4_3, data4_4]
noncomputable def data5_2 : Block := childBatch 16 0 138 3878 [data4_4, data4_5, data4_6]
noncomputable def data5_3 : Block := childBatch 16 0 867 3878 [data4_6, data4_7, data4_8, data4_9]
noncomputable def data5_4 : Block := childBatch 16 0 89 3878 [data4_9, data4_10, data4_11]
noncomputable def data5_5 : Block := childBatch 16 0 445 3879 [data4_11, data4_12]

noncomputable def data6_0 : Block := childBatch 16 0 0 4026 [data5_0, data5_1, data5_2]
noncomputable def data6_1 : Block := childBatch 16 0 914 4027 [data5_2, data5_3, data5_4, data5_5]

noncomputable def data7_0 : Block := childBatch 16 0 0 2242 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 2242 2243 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 2712 [data7_0, data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 968 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 43 [data9_0]

