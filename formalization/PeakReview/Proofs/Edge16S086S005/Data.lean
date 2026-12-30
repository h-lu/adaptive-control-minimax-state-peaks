module

public import PeakReview.Proofs.Edge16S086.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2859 3762 [Edge16S086.data21_63, Edge16S086.data21_64]
noncomputable def data0_1 : Block := childBatch 16 0 2944 3763 [Edge16S086.data21_64, Edge16S086.data21_65]
noncomputable def data0_2 : Block := childBatch 16 0 2895 3763 [Edge16S086.data21_65, Edge16S086.data21_66]
noncomputable def data0_3 : Block := childBatch 16 0 3092 3763 [Edge16S086.data21_66, Edge16S086.data21_67]
noncomputable def data0_4 : Block := childBatch 16 0 3328 3763 [Edge16S086.data21_67, Edge16S086.data21_68]
noncomputable def data0_5 : Block := childBatch 16 0 3578 3763 [Edge16S086.data21_68, Edge16S086.data21_69]
noncomputable def data0_6 : Block := childBatch 16 0 3667 3763 [Edge16S086.data21_69, Edge16S086.data21_70]
noncomputable def data0_7 : Block := childBatch 16 0 3708 3763 [Edge16S086.data21_70, Edge16S086.data21_71]
noncomputable def data0_8 : Block := childBatch 16 0 3646 3763 [Edge16S086.data21_71, Edge16S086.data21_72]
noncomputable def data0_9 : Block := childBatch 16 0 3623 3763 [Edge16S086.data21_72, Edge16S086.data21_73]
noncomputable def data0_10 : Block := childBatch 16 0 3611 3763 [Edge16S086.data21_73, Edge16S086.data21_74]
noncomputable def data0_11 : Block := childBatch 16 0 3658 3763 [Edge16S086.data21_74, Edge16S086.data21_75]

noncomputable def data1_0 : Block := childBatch 16 0 0 3828 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 109 3828 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 285 3828 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 366 3828 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 407 3828 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 308 3828 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 182 3828 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 42 3828 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 111 3828 [data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 3939 3828 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 3796 3828 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 3808 3829 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3993 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3993 3993 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3700 3994 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3307 3993 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2879 3994 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2480 3993 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 2196 3994 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 1890 3993 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 1521 3994 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1315 3993 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 964 3994 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 688 3993 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 353 3994 [data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 4004 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 4004 4004 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3315 4004 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 2134 4005 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 868 4004 [data2_3]
noncomputable def data3_5 : Block := childBatch 16 0 4872 4004 [data2_3, data2_4]
noncomputable def data3_6 : Block := childBatch 16 0 3749 4005 [data2_4, data2_5]
noncomputable def data3_7 : Block := childBatch 16 0 2577 4004 [data2_5, data2_6]
noncomputable def data3_8 : Block := childBatch 16 0 1594 4004 [data2_6, data2_7]
noncomputable def data3_9 : Block := childBatch 16 0 696 4005 [data2_7]
noncomputable def data3_10 : Block := childBatch 16 0 4701 4004 [data2_7, data2_8]
noncomputable def data3_11 : Block := childBatch 16 0 3811 4004 [data2_8, data2_9]
noncomputable def data3_12 : Block := childBatch 16 0 2978 4005 [data2_9, data2_10]
noncomputable def data3_13 : Block := childBatch 16 0 2245 4004 [data2_10, data2_11]
noncomputable def data3_14 : Block := childBatch 16 0 1539 4004 [data2_11, data2_12]
noncomputable def data3_15 : Block := childBatch 16 0 765 4005 [data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 3994 [data3_0]
noncomputable def data4_1 : Block := childBatch 16 0 3994 3994 [data3_0, data3_1]
noncomputable def data4_2 : Block := childBatch 16 0 3878 3995 [data3_1, data3_2]
noncomputable def data4_3 : Block := childBatch 16 0 3527 3994 [data3_2, data3_3]
noncomputable def data4_4 : Block := childBatch 16 0 3188 3994 [data3_3, data3_4]
noncomputable def data4_5 : Block := childBatch 16 0 2728 3995 [data3_4, data3_5]
noncomputable def data4_6 : Block := childBatch 16 0 2302 3994 [data3_5, data3_6]
noncomputable def data4_7 : Block := childBatch 16 0 1809 3994 [data3_6, data3_7]
noncomputable def data4_8 : Block := childBatch 16 0 1353 3995 [data3_7, data3_8]
noncomputable def data4_9 : Block := childBatch 16 0 901 3994 [data3_8, data3_9]
noncomputable def data4_10 : Block := childBatch 16 0 644 3994 [data3_9, data3_10]
noncomputable def data4_11 : Block := childBatch 16 0 438 3995 [data3_10, data3_11]
noncomputable def data4_12 : Block := childBatch 16 0 165 3994 [data3_11]
noncomputable def data4_13 : Block := childBatch 16 0 4159 3994 [data3_11, data3_12]
noncomputable def data4_14 : Block := childBatch 16 0 3865 3995 [data3_12, data3_13]
noncomputable def data4_15 : Block := childBatch 16 0 3754 3994 [data3_13, data3_14]
noncomputable def data4_16 : Block := childBatch 16 0 3674 3995 [data3_14, data3_15]

noncomputable def data5_0 : Block := childBatch 16 0 0 3944 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 550 3945 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 1144 3945 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 1923 3945 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 16 0 2666 3945 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 16 0 3292 3945 [data4_5, data4_6, data4_7]
noncomputable def data5_6 : Block := childBatch 16 0 508 3945 [data4_7, data4_8]
noncomputable def data5_7 : Block := childBatch 16 0 1012 3944 [data4_8, data4_9]
noncomputable def data5_8 : Block := childBatch 16 0 1733 3945 [data4_9, data4_10]
noncomputable def data5_9 : Block := childBatch 16 0 2438 3945 [data4_10, data4_11]
noncomputable def data5_10 : Block := childBatch 16 0 3090 3945 [data4_11, data4_12, data4_13]
noncomputable def data5_11 : Block := childBatch 16 0 129 3945 [data4_13, data4_14]
noncomputable def data5_12 : Block := childBatch 16 0 983 3945 [data4_14, data4_15]
noncomputable def data5_13 : Block := childBatch 16 0 1921 3945 [data4_15, data4_16]

noncomputable def data6_0 : Block := childBatch 16 0 0 3664 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1702 3664 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 16 0 1774 3664 [data5_3, data5_4, data5_5]
noncomputable def data6_3 : Block := childBatch 16 0 1784 3665 [data5_5, data5_6, data5_7]
noncomputable def data6_4 : Block := childBatch 16 0 1665 3664 [data5_7, data5_8, data5_9]
noncomputable def data6_5 : Block := childBatch 16 0 1649 3664 [data5_9, data5_10, data5_11]
noncomputable def data6_6 : Block := childBatch 16 0 1789 3665 [data5_11, data5_12, data5_13]

noncomputable def data7_0 : Block := childBatch 16 0 0 2205 [data6_0, data6_1, data6_2, data6_3, data6_4]
noncomputable def data7_1 : Block := childBatch 16 0 329 2205 [data6_4, data6_5, data6_6]

noncomputable def data8_0 : Block := childBatch 16 0 0 484 [data7_0, data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 60 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 6 [data9_0]

